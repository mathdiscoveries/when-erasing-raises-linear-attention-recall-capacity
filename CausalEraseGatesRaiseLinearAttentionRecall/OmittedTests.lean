/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.OmittedValue
public import CausalEraseGatesRaiseLinearAttentionRecall.OmittedValueOverlap
public import CausalEraseGatesRaiseLinearAttentionRecall.OmittedKeyTerm

/-!
# Joint estimates at one omitted index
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

variable (k : Sample r d m → EuclideanSpace ℝ (Fin d)) (hk : ∀ x, ‖k x‖ ≤ 1)
    (hmode : 1 ≤ A ∨ ((∀ x, k x = (x j).1.val) ∧
      ∀ x y, (∀ i, i ≠ j → x i = y i) → M x = M y))
    {B : ℝ}

include hm hf hk hmode in
theorem omitted_tests (hs : 0 ≤ s) (ha : 0 < A) (hb : 2*b ≤ (d:ℝ)*A^2)
    (hB : 0 < B) (hr : 2*b ≤ (r:ℝ)*B^2) :
    (sampleLaw r d m).real {x | ¬ (
      F x / r - s*(‖M x‖*√(F x))/r ≤ ‖U x j‖^2 ∧
      ∀ l, l ≠ j →
        |⟪U x l,U x j⟫_ℝ| ≤ B*(‖M x‖*‖U x l‖) ∧
        |⟪k x,U x l⟫_ℝ| ≤ A*‖U x l‖)} ≤
      4 * exp (-s/4) + m*(2*exp (-b) + 2*exp (-b)) := by
  let _ := sampleLaw_probability r d m
  refine failure_pair (omitted_value_energy j M hm hf hs) ?_
  apply failure_all
  intro l
  by_cases hl : l = j
  · simp [hl]
    positivity
  simpa only [hl,ne_eq,not_false_eq_true,true_implies] using
    (failure_pair (omitted_value_overlap j M hm hf l hl hB hr)
      (omitted_carried_term j M hm l k hk ha hb hmode))
end CausalEraseGatesRaiseLinearAttentionRecall
