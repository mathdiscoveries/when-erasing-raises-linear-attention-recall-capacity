/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.TraceLaplace
public import CausalEraseGatesRaiseLinearAttentionRecall.MatrixSum
public import CausalEraseGatesRaiseLinearAttentionRecall.TraceDecouple

/-!
# Exponential moment bound by coordinate resampling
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

/-- The test against fixed positive matrices is where the zero mean and
variance estimate enter. No commutation between different summands is needed. -/
theorem matrix_laplace
    (hv : ∀ P : Matrix ι ι ℝ, 0 ≤ P →
      (∑ i, ∫ t, ((X i t + (24:ℝ) • (X i t)^2) * P).trace ∂μ) ≤ P.trace / 2) :
    (∫ x, (cfc Real.exp (S x)).trace ∂(Measure.pi fun _ : J => μ)) ≤
      2 * (Fintype.card ι:ℝ) := by
  let ν := Measure.pi fun _ : J => μ
  let H (x) := cfc Real.exp (S x)
  let d := (Fintype.card ι:ℝ)
  let f (i : J) (x : J → α) := (X i (x i) * H x).trace
  let g (i : J) (x : J → α) := ∫ t, ((X i t + (24:ℝ) • (X i t)^2) * H x).trace ∂μ
  obtain ⟨h₁,h₂,h₃⟩ := sum_properties hm hh hb he
  have hf (i) : Integrable (f i) ν :=
    weight_integrable h₁ h₂ h₃ ((hm i).comp (measurable_pi_apply i)) (fun x => hb i (x i))
  have hg (i) : Integrable (g i) ν := by
    have hy : Measurable (fun t => X i t + (24:ℝ) • (X i t)^2) :=
      (hm i).add (((hm i).pow_const 2).const_smul (24:ℝ))
    exact (weight_integrable (μ := ν.prod μ) (h₁.comp measurable_fst)
      (fun z => h₂ z.1) (fun z => h₃ z.1) (hy.comp measurable_snd)
      (fun z => compensated_norm (hb i z.2))).integral_prod_left
  have hs : Integrable (fun x => (H x).trace) ν := sum_integrable μ hm hh hb he
  have hsf := integrable_finsetSum Finset.univ (fun i _ => hf i)
  have hsg := integrable_finsetSum Finset.univ (fun i _ => hg i)
  have ht : (∫ x, (H x).trace ∂ν) ≤ ∫ x, (d + ∑ i, f i x) ∂ν := by
    refine integral_mono hs ((integrable_const d).add hsf) (fun x => ?_)
    change (H x).trace ≤ d + ∑ i, f i x
    refine (trace_tangent (h₂ x)).trans_eq ?_
    change d + (S x * H x).trace = _
    conv_lhs => rw [he x,Finset.sum_mul,trace_sum]
  have hw : (∫ x, ∑ i, g i x ∂ν) ≤ ∫ x, (H x).trace / 2 ∂ν := by
    refine integral_mono hsg (hs.div_const 2) (fun x => ?_)
    exact hv (H x) (cfc_nonneg fun t _ => (exp_pos t).le)
  rw [integral_add (integrable_const d) hsf,integral_const,probReal_univ,one_smul,
    integral_finsetSum _ (fun i _ => hf i)] at ht
  rw [integral_finsetSum _ (fun i _ => hg i),integral_div] at hw
  have hz : (∑ i, ∫ x, f i x ∂ν) ≤ ∑ i, ∫ x, g i x ∂ν := by
    exact Finset.sum_le_sum fun i _ => trace_decouple μ h₁ h₂ h₃ i (hm i) (hh i) (hb i)
      (sum_change he i)
  change (∫ x, (H x).trace ∂ν) ≤ 2*d
  linarith only [ht,hw,hz]
end CausalEraseGatesRaiseLinearAttentionRecall
