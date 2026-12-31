/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.RankVariance

/-!
# Operator concentration for spherical writes
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {r d : ℕ} [NeZero r] [NeZero d] {J : Type} [Fintype J] [DecidableEq J]

/-- Operator estimate for independent rank-one writes. The key and
value at one time may coincide, as in the key covariance estimate. -/
theorem rank_concentration {v : α → Direction r} (hv : MeasurePreserving v μ (spherical r))
    {k : α → Direction d} (hk : MeasurePreserving k μ (spherical d))
    {w : J → α → ℝ} (hm : ∀ i, Measurable (w i))
    {b : J → ℝ} (hb : ∀ i x, |w i x| ≤ b i) {a : ℝ} (ha : 0 < a)
    (hs : ∀ i, b i ≤ a/128)
    (hr : (∑ i, (b i)^2 / r) ≤ a^2/48) (hd : (∑ i, (b i)^2 / d) ≤ a^2/48)
    (s : ℝ) :
    let X i x := w i x • vecMulVec (v x).val (k x).val
    (Measure.pi fun _ : J => μ).real
      {x | a*s ≤ ‖∑ i, (X i (x i) - ∫ t, X i t ∂μ)‖} ≤
      4 * (r + d : ℝ) * exp (-s) := by
  intro X
  have hX (i) : Measurable (X i) :=
    (hm i).smul (rank_continuous.measurable.comp (hk.measurable.prodMk hv.measurable))
  have hB (i x) : ‖X i x‖ ≤ a/128 := by
    dsimp only [X]
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (rank_norm _ _)).trans ((hb i x).trans (hs i))
  have hR := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => rank_variance hv k (hm i) (hb i))
  have hD := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => rank_variance hk v (hm i) (hb i))
  rw [← Finset.sum_smul] at hR hD
  have hV : (∑ i, ∫ x, X i x * (X i x)ᵀ ∂μ) ≤ (a^2/48) • (1 : Matrix (Fin r) (Fin r) ℝ) :=
    hR.trans (smul_le_smul_of_nonneg_right hr zero_le_one)
  have hW : (∑ i, ∫ x, (X i x)ᵀ * X i x ∂μ) ≤ (a^2/48) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    simpa only [X,transpose_smul,transpose_vecMulVec] using
      hD.trans (smul_le_smul_of_nonneg_right hd zero_le_one)
  simpa only [Fintype.card_fin] using raw_concentration μ ha hX hB hV hW s
end CausalEraseGatesRaiseLinearAttentionRecall
