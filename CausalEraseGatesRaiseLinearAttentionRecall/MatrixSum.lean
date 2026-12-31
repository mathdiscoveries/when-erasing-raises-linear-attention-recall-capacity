/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.TraceIntegral
public import CausalEraseGatesRaiseLinearAttentionRecall.Refresh

/-!
# Bounded Hermitian sums on a finite product
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {ι J α : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype J] [DecidableEq J] [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
variable {X : J → α → Matrix ι ι ℝ}
  (hm : ∀ i, Measurable (X i)) (hh : ∀ i t, (X i t).IsHermitian)
  (hb : ∀ i t, ‖X i t‖ ≤ 1/32)
  {S : (J → α) → Matrix ι ι ℝ} (he : ∀ x, S x = ∑ i, X i (x i))
include hm hh hb he

omit [Nonempty ι] [DecidableEq J] in
theorem sum_properties : Measurable S ∧ (∀ x, (S x).IsHermitian) ∧
    ∀ x, ‖S x‖ ≤ ∑ _ : J, (1:ℝ)/32 := by
  refine ⟨?_,?_,?_⟩
  · rw [funext he]
    exact Finset.measurable_fun_sum _ fun i _ => (hm i).comp (measurable_pi_apply i)
  · intro x
    rw [he,IsHermitian,conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ => (hh i _).eq
  · intro x
    rw [he]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hb i _)

omit [DecidableEq J] in
theorem sum_integrable :
    Integrable (fun x => (cfc Real.exp (S x)).trace) (Measure.pi fun _ : J => μ) := by
  obtain ⟨h₁,h₂,h₃⟩ := sum_properties hm hh hb he
  simpa only [Matrix.one_mul] using weight_integrable (μ := Measure.pi fun _ : J => μ)
    h₁ h₂ h₃ (measurable_const (a := (1 : Matrix ι ι ℝ))) (fun _ => le_rfl)

omit hm hh hb [Nonempty ι] [Fintype ι] [DecidableEq ι] [MeasurableSpace α] in
theorem sum_change (i : J) (x : J → α) (u v : α) :
    S (Function.update x i u) - S (Function.update x i v) = X i u - X i v := by
  rw [he,he,← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp
end CausalEraseGatesRaiseLinearAttentionRecall
