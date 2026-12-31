/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.RankEstimate

/-!
# Variance of bounded writes with spherical marginals
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {r d : ℕ} [NeZero r] [NeZero d]

omit [NeZero d] in
/-- The variance bound also holds when the bounded coefficient depends on
the sampled direction. -/
theorem weighted_projector {v : α → Direction r} (hv : MeasurePreserving v μ (spherical r))
    {w : α → ℝ} (hm : Measurable w) {b : ℝ} (hb : ∀ x, |w x| ≤ b) :
    (∫ x, w x ^ 2 • vecMulVec (v x).val (v x).val ∂μ) ≤
      (b^2 / r : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ) := by
  let P (y : Direction r) := vecMulVec y.val y.val
  have hc : Continuous P := rank_continuous.comp (continuous_id.prodMk continuous_id)
  have hp : Measurable (fun x => P (v x)) := hc.measurable.comp hv.measurable
  have hi : Integrable (fun x => P (v x)) μ :=
    Integrable.of_bound hp.aestronglyMeasurable 1 (ae_of_all _ fun x => rank_norm _ _)
  have hj : Integrable (fun x => w x ^ 2 • P (v x)) μ := by
    apply Integrable.of_bound (((hm.pow_const 2).smul hp).aestronglyMeasurable) (b^2)
    refine ae_of_all _ fun x => ?_
    change ‖w x ^ 2 • P (v x)‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_right (sq_nonneg _) (rank_norm _ _)).trans
      (by simpa using pow_le_pow_left₀ (abs_nonneg _) (hb x) 2)
  have hpi : (∫ x, P (v x) ∂μ) = (1/(r:ℝ)) • (1 : Matrix (Fin r) (Fin r) ℝ) := by
    rw [← integral_map hv.measurable.aemeasurable hc.measurable.aestronglyMeasurable,hv.map_eq]
    exact projector_mean _
  have hk : Integrable (fun x => b^2 • P (v x)) μ := hi.smul (b^2)
  refine (integral_mono hj hk (fun x => ?_)).trans (le_of_eq ?_)
  · exact smul_le_smul_of_nonneg_right
      (show w x ^ 2 ≤ b^2 by simpa using pow_le_pow_left₀ (abs_nonneg _) (hb x) 2)
      (projector_nonneg (v x))
  · rw [integral_smul,hpi,smul_smul,mul_one_div]

omit [NeZero d] in
/-- Covariance in the value coordinates of a single weighted write. -/
theorem rank_variance {v : α → Direction r} (hv : MeasurePreserving v μ (spherical r))
    (k : α → Direction d) {w : α → ℝ} (hm : Measurable w) {b : ℝ} (hb : ∀ x, |w x| ≤ b) :
    let X (x : α) := w x • vecMulVec (v x).val (k x).val
    (∫ x, X x * (X x)ᵀ ∂μ) ≤ (b^2 / r : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ) := by
  simp only [transpose_smul,transpose_vecMulVec,Matrix.smul_mul,Matrix.mul_smul,
    vecMulVec_mul_vecMulVec,unit_dot,one_smul,smul_smul]
  simpa only [sq] using weighted_projector hv hm hb
end CausalEraseGatesRaiseLinearAttentionRecall
