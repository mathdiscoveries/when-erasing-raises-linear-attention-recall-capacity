/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.IndependentConcentration

/-!
# Second moments for sparse corrections
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
variable {α E : Type} [MeasurableSpace α] [NormedAddCommGroup E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] (μ : Measure α) [IsFiniteMeasure μ]

/-- Retain the small support probability even when the high-probability
norm bound and the support depend on the same observation. -/
theorem sparse_second_moment {Y : α → E} (hm : Measurable Y)
    {B u : ℝ} (hb : ∀ t, ‖Y t‖ ≤ B) :
    (∫ t, ‖Y t‖^2 ∂μ) ≤
      μ.real {t | Y t ≠ 0} * u^2 + μ.real {t | u < ‖Y t‖} * B^2 := by
  let S := {t | Y t ≠ 0}
  let T := {t | u < ‖Y t‖}
  have hs : MeasurableSet S := measurableSet_eq_fun hm measurable_const |>.compl
  have ht : MeasurableSet T := measurableSet_lt measurable_const hm.norm
  have hi : Integrable (fun t => ‖Y t‖^2) μ := by
    apply Integrable.of_bound ((hm.norm.pow_const 2).aestronglyMeasurable) (B^2)
    exact ae_of_all _ fun t => by
      simpa using pow_le_pow_left₀ (norm_nonneg _) (hb t) 2
  have h1 := (integrable_const (μ := μ) (u^2)).indicator hs
  have h2 := (integrable_const (μ := μ) (B^2)).indicator ht
  refine (integral_mono hi (h1.add h2) ?_).trans (le_of_eq ?_)
  · intro t
    simp only [Pi.add_apply]
    by_cases he : t ∈ T
    · rw [Set.indicator_of_mem he]
      exact le_add_of_nonneg_of_le (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)
        (pow_le_pow_left₀ (norm_nonneg _) (hb t) 2)
    rw [Set.indicator_of_notMem he,add_zero]
    by_cases hz : t ∈ S
    · rw [Set.indicator_of_mem hz]
      exact pow_le_pow_left₀ (norm_nonneg _) (le_of_not_gt he) 2
    have h0 : Y t = 0 := not_not.mp hz
    simp [h0,Set.indicator_of_notMem hz]
  · simp only [Pi.add_apply]
    rw [integral_add h1 h2,integral_indicator hs,integral_indicator ht,
      setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul]

end CausalEraseGatesRaiseLinearAttentionRecall
