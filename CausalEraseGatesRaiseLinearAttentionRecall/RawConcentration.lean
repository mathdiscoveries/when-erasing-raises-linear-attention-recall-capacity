/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.CenterVariance
public import CausalEraseGatesRaiseLinearAttentionRecall.RectangularConcentration

/-!
# The operator estimate in terms of raw second moments
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
variable [Nonempty m] [Nonempty n] {J : Type} [Fintype J] [DecidableEq J]

/-- Operator estimate with deterministic raw bounds. The two variance
budgets are taken before subtracting the mean. -/
theorem raw_concentration {Y : J → α → Matrix m n ℝ}
    {a : ℝ} (ha : 0 < a) (hm : ∀ i, Measurable (Y i))
    (hb : ∀ i t, ‖Y i t‖ ≤ a/128)
    (hv : (∑ i, ∫ t, Y i t * (Y i t)ᵀ ∂μ) ≤ (a^2/48) • (1 : Matrix m m ℝ))
    (hw : (∑ i, ∫ t, (Y i t)ᵀ * Y i t ∂μ) ≤ (a^2/48) • (1 : Matrix n n ℝ))
    (s : ℝ) :
    (Measure.pi fun _ : J => μ).real
      {x | a*s ≤ ‖∑ i, (Y i (x i) - ∫ t, Y i t ∂μ)‖} ≤
      4 * (Fintype.card m + Fintype.card n : ℝ) * exp (-s) := by
  let Z i t := Y i t - ∫ u, Y i u ∂μ
  let X i t := a⁻¹ • Z i t
  have hm' (i) : Measurable (X i) := by
    have hz : Measurable (Z i) := (hm i).sub measurable_const
    exact hz.const_smul a⁻¹
  have hb' (i t) : ‖X i t‖ ≤ 1/64 := by
    have h := norm_integral_le_of_norm_le_const (ae_of_all μ (hb i))
    rw [probReal_univ,mul_one] at h
    rw [show X i t = a⁻¹ • Z i t from rfl,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ ha]
    exact (norm_sub_le _ _).trans (by linarith [hb i t])
  have h0 (i) : (∫ t, X i t ∂μ) = 0 := by
    have hi : Integrable (Y i) μ :=
      Integrable.of_bound (hm i).aestronglyMeasurable _ (ae_of_all _ (hb i))
    simp [X,Z,integral_smul,integral_sub hi (integrable_const _)]
  have he : a⁻¹ * a⁻¹ * (a^2/48) = 1/48 := by field_simp
  have hv' : (∑ i, ∫ t, X i t * (X i t)ᵀ ∂μ) ≤ ((1:ℝ)/48) • (1 : Matrix m m ℝ) := by
    simp only [X,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,integral_smul,
      ← Finset.smul_sum,smul_smul]
    have h := (Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => outer_variance μ (hm i) (hb i))).trans hv
    have e := smul_le_smul_of_nonneg_left h (show 0 ≤ a⁻¹ * a⁻¹ by positivity)
    rwa [smul_smul,he] at e
  have hw' : (∑ i, ∫ t, (X i t)ᵀ * X i t ∂μ) ≤ ((1:ℝ)/48) • (1 : Matrix n n ℝ) := by
    simp only [X,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,integral_smul,
      ← Finset.smul_sum,smul_smul]
    have h := (Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => inner_variance μ (hm i) (hb i))).trans hw
    have e := smul_le_smul_of_nonneg_left h (show 0 ≤ a⁻¹ * a⁻¹ by positivity)
    rwa [smul_smul,he] at e
  have h := rectangular_concentration μ hm' hb' (S := fun x => ∑ i, X i (x i))
    (fun _ => rfl) h0 hv' hw' s
  simpa only [X,Z,← Finset.smul_sum,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le),
    inv_mul_eq_div,le_div_iff₀ ha,mul_comm a] using h
end CausalEraseGatesRaiseLinearAttentionRecall
