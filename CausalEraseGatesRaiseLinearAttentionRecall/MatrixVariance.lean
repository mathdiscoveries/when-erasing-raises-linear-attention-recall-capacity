/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.MatrixSum

/-!
# Testing the matrix variance against a positive matrix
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

omit [DecidableEq J] in
include hm hb in
theorem variance_test
    (h0 : ∀ i, (∫ t, X i t ∂μ) = 0)
    (hv : (∑ i, ∫ t, (X i t)^2 ∂μ) ≤ ((1:ℝ)/48) • (1 : Matrix ι ι ℝ))
    (P : Matrix ι ι ℝ) (hp : 0 ≤ P) :
    (∑ i, ∫ t, ((X i t + (24:ℝ) • (X i t)^2) * P).trace ∂μ) ≤ P.trace / 2 := by
  let L : Matrix ι ι ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun Z => (Z * P).trace
      map_add' := by intro U V; rw [Matrix.add_mul,trace_add]
      map_smul' := by intro r U; rw [Matrix.smul_mul,trace_smul]; rfl }
  have hi (i) : Integrable (X i) μ :=
    Integrable.of_bound (hm i).aestronglyMeasurable _ (ae_of_all _ (hb i))
  have hj (i) : Integrable (fun t => (X i t)^2) μ :=
    Integrable.of_bound ((hm i).pow_const 2).aestronglyMeasurable ((1/32:ℝ)^2)
      (ae_of_all _ fun t => (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (hb i t) 2))
  have ht (i) : (∫ t, ((X i t + (24:ℝ) • (X i t)^2) * P).trace ∂μ) =
      24 * ((∫ t, (X i t)^2 ∂μ) * P).trace := by
    have h : Integrable (fun t => X i t + (24:ℝ) • (X i t)^2) μ :=
      (hi i).add ((hj i).smul (24:ℝ))
    change (∫ t, L.toContinuousLinearMap (X i t + (24:ℝ) • (X i t)^2) ∂μ) = _
    rw [L.toContinuousLinearMap.integral_comp_comm h,integral_add (hi i) (show Integrable (fun t => (24:ℝ) • (X i t)^2) μ from (hj i).smul (24:ℝ)),
      h0,zero_add,integral_smul,map_smul]
    rfl
  simp_rw [ht]
  rw [← Finset.mul_sum,← trace_sum,← Finset.sum_mul]
  have h := trace_order hv hp
  rw [Matrix.smul_mul,Matrix.one_mul,trace_smul,smul_eq_mul] at h
  linarith
end CausalEraseGatesRaiseLinearAttentionRecall
