/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Radial

/-!
# A one-step bound with rare large increments
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

omit [InnerProductSpace ℝ E] in
theorem radial_integrable {X : α → E} (h : AEStronglyMeasurable X μ) (s : ℝ) :
    Integrable (fun t => min (Real.exp (√(1+‖X t‖^2)-s)) 1) μ := by
  have hc : Continuous (fun x : E => min (Real.exp (√(1+‖x‖^2)-s)) 1) := by fun_prop
  refine Integrable.of_bound (hc.comp_aestronglyMeasurable h) 1 (ae_of_all _ fun t => ?_)
  simp only [Real.norm_eq_abs, abs_of_nonneg (le_min (exp_pos _).le zero_le_one), min_le_right]

/-- One conditional step of the vector estimate in Section 1.5. -/
theorem radial_drift [CompleteSpace E] (x : E) (s : ℝ) {Y : α → E}
    (hy : Integrable Y μ) (hs : Integrable (fun t => ‖Y t‖^2) μ)
    (hm : ∫ t, Y t ∂μ = 0)
    {v p : ℝ} (hv : (∫ t, ‖Y t‖^2 ∂μ) ≤ v)
    (hp : μ.real {t | 1/2 < ‖Y t‖} ≤ p) (he : MeasurableSet {t | 1/2 < ‖Y t‖}) :
    (∫ t, min (exp (√(1+‖x+Y t‖^2)-s)) 1 ∂μ) ≤
      min (exp (√(1+‖x‖^2)-s)) 1 * exp (5*v) + p := by
  obtain ⟨u,hu⟩ := radial_majorant x s
  let c := min (exp (√(1+‖x‖^2)-s)) 1
  let B := {t | 1/2 < ‖Y t‖}
  have hi : Integrable (fun t => ⟪u,Y t⟫_ℝ) μ := hy.const_inner u
  have hj : Integrable (fun t => 1 + ⟪u,Y t⟫_ℝ) μ := (integrable_const (1:ℝ) (μ := μ)).add hi
  have hk := (hj.add (hs.const_mul 5)).const_mul c
  have hb : Integrable (B.indicator (fun _ => (1:ℝ))) μ := (integrable_const _).indicator he
  refine le_trans (integral_mono
    (radial_integrable (aestronglyMeasurable_const.add hy.aestronglyMeasurable) s)
    (hk.add hb) ?_) ?_
  · intro t
    simpa [Set.indicator,B,c] using hu (Y t)
  simp only [Pi.add_apply] at hk ⊢
  have he' : (∫ t, B.indicator (fun _ => (1:ℝ)) t ∂μ) = μ.real B := integral_indicator_one he
  rw [integral_add hk hb,he',integral_const_mul,
    integral_add hj (hs.const_mul 5),integral_add (integrable_const _) hi,
    integral_const,probReal_univ,one_smul,integral_inner hy,hm,inner_zero_right,
    integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (by linarith [Real.add_one_le_exp (5*v)]) (le_min (exp_pos _).le zero_le_one)) hp

end CausalEraseGatesRaiseLinearAttentionRecall
