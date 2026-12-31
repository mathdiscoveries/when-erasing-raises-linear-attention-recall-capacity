/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.MatrixMoment
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Comparison with raw second moments
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem integral_transpose {Y : α → Matrix m n ℝ} (hi : Integrable Y μ) :
    (∫ t, (Y t)ᵀ ∂μ) = (∫ t, Y t ∂μ)ᵀ := by
  let L : Matrix m n ℝ →ₗ[ℝ] Matrix n m ℝ :=
    { toFun := transpose
      map_add' := transpose_add
      map_smul' := by intro r U; simp }
  exact L.toContinuousLinearMap.integral_comp_comm hi

/-- Removes the mean before using the dilation's first variance bound. -/
theorem outer_variance {Y : α → Matrix m n ℝ} {b : ℝ}
    (hm : Measurable Y) (hb : ∀ t, ‖Y t‖ ≤ b) :
    let M := ∫ t, Y t ∂μ
    (∫ t, (Y t - M) * (Y t - M)ᵀ ∂μ) ≤ ∫ t, Y t * (Y t)ᵀ ∂μ := by
  intro M
  let L : Matrix m n ℝ →ₗ[ℝ] Matrix m m ℝ :=
    { toFun := fun U => U * Mᵀ + M * Uᵀ
      map_add' := by intro U V; rw [transpose_add,Matrix.add_mul,Matrix.mul_add]; abel
      map_smul' := by
        intro r U
        rw [transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_add]
        rfl }
  have hi : Integrable Y μ :=
    Integrable.of_bound hm.aestronglyMeasurable _ (ae_of_all _ hb)
  have hj : Integrable (fun t => L.toContinuousLinearMap (Y t)) μ :=
    L.toContinuousLinearMap.integrable_comp hi
  have hk := outer_integrable μ hm hb
  have he (t) : (Y t - M) * (Y t - M)ᵀ =
      Y t * (Y t)ᵀ - L.toContinuousLinearMap (Y t) + M * Mᵀ := by
    change _ = _ - (Y t * Mᵀ + M * (Y t)ᵀ) + _
    rw [transpose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub]
    abel
  simp_rw [he]
  have hl : Integrable (fun t => Y t * (Y t)ᵀ - L.toContinuousLinearMap (Y t)) μ := hk.sub hj
  rw [integral_add hl (integrable_const _),integral_sub hk hj,
    L.toContinuousLinearMap.integral_comp_comm hi,integral_const,probReal_univ,one_smul]
  have hp := (posSemidef_self_mul_conjTranspose M).nonneg
  rw [conjTranspose_eq_transpose_of_trivial] at hp
  change _ - (M * Mᵀ + M * Mᵀ) + M * Mᵀ ≤ _
  rw [← sub_sub,sub_add_cancel]
  exact sub_le_self _ hp

theorem inner_variance {Y : α → Matrix m n ℝ} {b : ℝ}
    (hm : Measurable Y) (hb : ∀ t, ‖Y t‖ ≤ b) :
    let M := ∫ t, Y t ∂μ
    (∫ t, (Y t - M)ᵀ * (Y t - M) ∂μ) ≤ ∫ t, (Y t)ᵀ * Y t ∂μ := by
  have hi : Integrable Y μ :=
    Integrable.of_bound hm.aestronglyMeasurable _ (ae_of_all _ hb)
  simpa only [integral_transpose μ hi,transpose_sub,transpose_transpose] using
    outer_variance μ (transpose_measurable hm) (fun t => (transpose_norm _).le.trans (hb t))
end CausalEraseGatesRaiseLinearAttentionRecall
