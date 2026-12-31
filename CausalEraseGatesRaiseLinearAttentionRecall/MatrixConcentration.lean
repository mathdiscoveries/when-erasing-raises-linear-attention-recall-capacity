/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.MatrixVariance
public import CausalEraseGatesRaiseLinearAttentionRecall.MatrixLaplace

/-!
# Operator norm concentration for independent symmetric matrices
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

/-- Independent symmetric summands, normalized to a common operator
bound and a bound on the sum of the second moments in the PSD order. -/
theorem matrix_concentration
    (h0 : ∀ i, (∫ t, X i t ∂μ) = 0)
    (hv : (∑ i, ∫ t, (X i t)^2 ∂μ) ≤ ((1:ℝ)/48) • (1 : Matrix ι ι ℝ))
    (s : ℝ) :
    (Measure.pi fun _ : J => μ).real {x | s ≤ ‖S x‖} ≤ 4 * Fintype.card ι * exp (-s) := by
  let ν := Measure.pi fun _ : J => μ
  let Y (i : J) (t : α) := -X i t
  let R (x : J → α) := -S x
  have hm' (i) : Measurable (Y i) := (hm i).neg
  have hh' (i t) : (Y i t).IsHermitian := (hh i t).neg
  have hb' (i t) : ‖Y i t‖ ≤ 1/32 := by simpa [Y] using hb i t
  have he' (x) : R x = ∑ i, Y i (x i) := by simp [R,Y,he]
  have ho' (i) : (∫ t, Y i t ∂μ) = 0 := by simp [Y,integral_neg,h0]
  have hv' : (∑ i, ∫ t, (Y i t)^2 ∂μ) ≤ ((1:ℝ)/48) • (1 : Matrix ι ι ℝ) := by
    simpa only [Y,neg_sq] using hv
  have hu := matrix_laplace μ hm hh hb he (variance_test μ hm hb h0 hv)
  have hl := matrix_laplace μ hm' hh' hb' he' (variance_test μ hm' hb' ho' hv')
  have hi := sum_integrable μ hm hh hb he
  have hj := sum_integrable μ hm' hh' hb' he'
  obtain ⟨hmS,hhS,_⟩ := sum_properties hm hh hb he
  rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos s),
    ← integral_indicator_one (measurableSet_le measurable_const hmS.norm),← integral_mul_const]
  refine (integral_mono_of_nonneg ?_ (hi.add hj) ?_).trans ?_
  · exact ae_of_all _ fun x => mul_nonneg
      (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (exp_pos _).le
  · refine ae_of_all _ fun x => le_trans ?_ (trace_norm_exp (hhS x))
    dsimp only
    by_cases hx : s ≤ ‖S x‖
    · rw [Set.indicator_of_mem (show x ∈ {x | s ≤ ‖S x‖} from hx),Pi.one_apply,one_mul]
      exact exp_le_exp.mpr hx
    rw [Set.indicator_of_notMem (show x ∉ {x | s ≤ ‖S x‖} from hx),zero_mul]
    exact (exp_pos _).le
  · simp only [Pi.add_apply]
    rw [integral_add hi hj]
    linarith only [hu,hl]
end CausalEraseGatesRaiseLinearAttentionRecall
