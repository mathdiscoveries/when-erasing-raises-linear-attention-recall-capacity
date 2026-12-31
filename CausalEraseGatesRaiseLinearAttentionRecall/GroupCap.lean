/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.LinearDeviation
public import CausalEraseGatesRaiseLinearAttentionRecall.Resample

/-!
# Simultaneous cap tests for short danger lists
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace α] {q : ℕ} [NeZero q]

/-- Resampling the entire candidate set gives a power of the one-point cap
probability. The length restriction belongs to the estimated event. -/
theorem group_cap (μ : Measure α) [IsProbabilityMeasure μ] (J : Finset ι)
    {v : α → Direction q} (hv : MeasurePreserving v μ (spherical q))
    (F : (ι → α) → EuclideanSpace ℝ (Fin q)) (hm : Measurable F)
    (hf : ∀ x y, (∀ i, i ∉ J → x i = y i) → F x = F y)
    {a b C : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 2*C*b ≤ (q:ℝ)*a^2) :
    (Measure.pi fun _ : ι => μ).real
      {x | ‖F x‖^2 ≤ C ∧ ∀ j ∈ J, a ≤ ⟪F x,(v (x j)).val⟫_ℝ} ≤ exp (-b) ^ J.card := by
  let _ := spherical_probability q
  refine section_bound μ Jᶜ ?_ (by positivity) ?_
  swap
  · intro z
    have he (x : ι → α) : F (fun i => if i ∈ Jᶜ then z i else x i) = F z :=
      hf _ _ (fun i hi => by simp [hi])
    by_cases hz : ‖F z‖^2 ≤ C
    · let E := {u : Direction q | a ≤ ⟪F z,u.val⟫_ℝ}
      have hu : μ.real (v ⁻¹' E) ≤ exp (-b) :=
        (ENNReal.toReal_mono (measure_ne_top _ _) (hv.measure_preimage_le E)).trans
          (deviation_upper _ ha (by nlinarith))
      refine le_trans (b := (Measure.pi fun _ : ι => μ).real
        ((J : Set ι).pi fun _ => v ⁻¹' E)) (measureReal_mono ?_) ?_
      · intro x hx j hj
        simp only [Set.mem_ofPred_eq,he] at hx
        change j ∈ J at hj
        simpa [hj,E] using hx.2 j hj
      rw [measureReal_def,Measure.pi_pi_finset,Finset.prod_const,ENNReal.toReal_pow]
      exact pow_le_pow_left₀ ENNReal.toReal_nonneg hu _
    simp only [Set.mem_ofPred_eq,he,hz,false_and,Set.ofPred_false,measureReal_empty]
    positivity
  have hv' := hv.measurable
  rw [Set.ofPred_and]
  refine MeasurableSet.inter (measurableSet_le (by fun_prop) measurable_const) ?_
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_le measurable_const (by fun_prop)
end CausalEraseGatesRaiseLinearAttentionRecall
