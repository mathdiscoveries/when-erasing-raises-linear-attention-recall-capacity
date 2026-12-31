/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.OmittedTests
public import CausalEraseGatesRaiseLinearAttentionRecall.OmittedStability

/-!
# Simultaneous coherence and energy bounds for projected values
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d m : ℕ} [NeZero r] [NeZero d] (J : Finset (Fin m))
    (S : Sample r d m → Matrix (Fin r) (Fin d) ℝ)
    (M : Fin m → Sample r d m → Matrix (Fin r) (Fin d) ℝ)
    (k : Fin m → Sample r d m → EuclideanSpace ℝ (Fin d))
    (w : Fin m → Sample r d m → ℝ)
    {s A B b a L N H W R C : ℝ}
local notation "V" => (fun (x : Sample r d m) i => Subtype.val (Prod.snd (x i)))
local notation "U" => (fun (x : Sample r d m) i => Matrix.toEuclideanLin (Matrix.transpose (S x)) (V x i))
local notation "F" => (fun (x : Sample r d m) => Matrix.trace (Matrix.transpose (S x)*S x))

set_option maxHeartbeats 400000 in
/-- Section 3.7, (3.10) for a batch J. The matrix after omission may
depend on the omitted key in the contraction case A ≥ 1. Energy,
weight and coherence tests on the full sample are premises inside the event. -/
theorem projected_incoherence
    (hm : ∀ j ∈ J, Measurable (M j))
    (hf : ∀ j ∈ J, ∀ x y, (x j).1 = (y j).1 → (∀ i, i ≠ j → x i = y i) → M j x = M j y)
    (hk : ∀ j ∈ J, ∀ x, ‖k j x‖ ≤ 1)
    (hmode : ∀ j ∈ J, 1 ≤ A ∨ ((∀ x, k j x = (x j).1.val) ∧
      ∀ x y, (∀ i, i ≠ j → x i = y i) → M j x = M j y))
    (hs : 0 ≤ s) (ha : 0 < A) (hb : 2*b ≤ (d:ℝ)*A^2)
    (hB : 0 < B) (hr : 2*b ≤ (r:ℝ)*B^2) (hW : W ≤ L)
    (he : (√a + W)^2 ≤ (L-W)^2/r - s*((H+W)*(N+W))/r) :
    (sampleLaw r d m).real {x | ¬ ∀ j ∈ J,
      S x = M j x + w j x • vecMulVec (V x j).ofLp (k j x).ofLp →
      |w j x| ≤ W → L ≤ √(F x) → √(F x) ≤ N → ‖S x‖ ≤ H →
      a ≤ ‖U x j‖^2 ∧ ∀ l, l ≠ j → ‖U x j‖ ≤ C → ‖U x l‖ ≤ C →
        |⟪V x j,V x l⟫_ℝ| ≤ R →
        |⟪U x j,U x l⟫_ℝ| ≤ B*((H+W)*(C+W*R)) + W*(A*(C+W*R)) + W*R*C} ≤
      J.card * (4 * exp (-s/4) + m*(2*exp (-b) + 2*exp (-b))) := by
  let _ := sampleLaw_probability r d m
  apply bad_family
  intro j hj
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (omitted_tests j (M j) (hm j hj) (hf j hj) (k j) (hk j hj) (hmode j hj) hs ha hb hB hr)
  intro x hx hh
  apply hx
  intro h hw hl hn ho
  refine ⟨omitted_floor (x j).2 (k j x) h (hk j hj x) hw hs hW hl hn ho he hh.1,
    fun l hne h₁ h₂ h₃ => ?_⟩
  exact omitted_pair (x j).2 (k j x) h (hk j hj x) hw (x l).2 ha.le hB.le ho h₁ h₂ h₃
    (hh.2 l hne).1 (hh.2 l hne).2
end CausalEraseGatesRaiseLinearAttentionRecall
