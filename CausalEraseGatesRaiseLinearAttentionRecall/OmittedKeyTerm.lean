/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.EpochImages

/-!
# The key term for an omitted write in the projected pair estimate
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d m : ℕ} [NeZero r] [NeZero d] (j : Fin m)
    (M : Sample r d m → Matrix (Fin r) (Fin d) ℝ)
    (hm : Measurable M)
    (hf : ∀ x y, (x j).1 = (y j).1 → (∀ i, i ≠ j → x i = y i) → M x = M y)
    {s A b : ℝ}
local notation "V" => (fun (x : Sample r d m) i => Subtype.val (Prod.snd (x i)))
local notation "U" => (fun (x : Sample r d m) i => Matrix.toEuclideanLin (Matrix.transpose (M x)) (V x i))
local notation "F" => (fun (x : Sample r d m) => Matrix.trace (Matrix.transpose (M x)*M x))

include hm in
theorem omitted_key_term (l : Fin m)
    (hfix : ∀ x y, (∀ i, i ≠ j → x i = y i) → M x = M y)
    (ha : 0 < A) (hb : 2*b ≤ (d:ℝ)*A^2) :
    (sampleLaw r d m).real {x | ¬ |⟪(x j).1.val,U x l⟫_ℝ| ≤ A*‖U x l‖} ≤
      2*exp (-b) := by
  have h := epoch_key {j} M hm
    (fun x y he => hfix _ _ fun i hi => he i (by simpa using hi))
    (Finset.mem_singleton_self j) l ha hb
  simp only [← LinearMap.adjoint_inner_left,← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    conjTranspose_eq_transpose_of_trivial] at h
  let _ := sampleLaw_probability r d m
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans h
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx ⊢
  rwa [real_inner_comm]

include hm in
/-- Use the fresh-key estimate for a write, and contraction for a key
carried through the rest of an erase epoch. -/
theorem omitted_carried_term (l : Fin m)
    (k : Sample r d m → EuclideanSpace ℝ (Fin d)) (hk : ∀ x, ‖k x‖ ≤ 1)
    (ha : 0 < A) (hb : 2*b ≤ (d:ℝ)*A^2)
    (hmode : 1 ≤ A ∨ ((∀ x, k x = (x j).1.val) ∧
      ∀ x y, (∀ i, i ≠ j → x i = y i) → M x = M y)) :
    (sampleLaw r d m).real {x | ¬ |⟪k x,U x l⟫_ℝ| ≤ A*‖U x l‖} ≤
      2*exp (-b) := by
  rcases hmode with h|⟨h,hfix⟩
  · have he (x) : |⟪k x,U x l⟫_ℝ| ≤ A*‖U x l‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ((hk x).trans h)
        (norm_nonneg _))
    simp only [he,not_true_eq_false,Set.ofPred_false,measureReal_empty]
    positivity
  simp only [h]
  exact omitted_key_term j M hm l hfix ha hb
end CausalEraseGatesRaiseLinearAttentionRecall
