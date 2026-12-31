/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.FactorLaw
public import CausalEraseGatesRaiseLinearAttentionRecall.Probability

/-!
# Integrating a uniform conditional estimate over the driving keys
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory

theorem sample_section {r d m : ℕ} [NeZero d] [NeZero r]
    {U : Set (Fin m → Direction d)} (hU : MeasurableSet U)
    {E : Set ((Fin m → Direction d) × (Fin m → Direction r))} (hE : MeasurableSet E)
    {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ y ∈ U, (Measure.pi fun _ : Fin m => spherical r).real {x | (y,x) ∈ E} ≤ p) :
    (sampleLaw r d m).real {z | ((fun i => (z i).1),fun i => (z i).2) ∈ E} ≤
    (Measure.pi fun _ : Fin m => spherical d).real Uᶜ + p := by
  let _ := spherical_probability r
  let _ := spherical_probability d
  let μ := Measure.pi fun _ : Fin m => spherical d
  let ν := Measure.pi fun _ : Fin m => spherical r
  let _ : IsProbabilityMeasure μ := by unfold μ; infer_instance
  let _ : IsProbabilityMeasure ν := by unfold ν; infer_instance
  have he := measurePreserving_arrowProdEquivProdArrow (Direction d) (Direction r)
    (Fin m) (fun _ => spherical d) (fun _ => spherical r)
  have heq : (μ.prod ν).real E =
      (sampleLaw r d m).real {z | ((fun i => (z i).1),fun i => (z i).2) ∈ E} := by
    unfold μ ν
    rw [measureReal_def,← he.map_eq,Measure.map_apply he.measurable hE]
    rfl
  rw [← heq]
  let A : Set ((Fin m → Direction d) × (Fin m → Direction r)) := Prod.fst ⁻¹' U
  have hA : MeasurableSet A := measurable_fst hU
  refine (measureReal_mono (s₂ := Aᶜ ∪ (A ∩ E)) ?_ (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add ?_ ?_))
  · intro z hz
    exact or_iff_not_imp_left.mpr fun hn => ⟨not_not.mp hn,hz⟩
  · change (μ.prod ν).real (Prod.fst ⁻¹' Uᶜ) ≤ μ.real Uᶜ
    rw [measureReal_def,← Measure.map_apply measurable_fst hU.compl,Measure.map_fst_prod,
      measure_univ,one_smul]
    exact le_rfl
  have hh : ∀ y, ν.real {x | (y, id x) ∈ A ∩ E} ≤ p := by
    intro y
    by_cases hy : y ∈ U
    · exact (measureReal_mono (s₂ := {x | (y,x) ∈ E}) (fun _ hx => hx.2)
        (measure_ne_top _ _)).trans (h y hy)
    · simpa [A,hy] using hp
  have hb := fresh_factor_bound μ ν measurable_id (hA.inter hE) hp hh
  change ((μ.prod ν).map id).real (A ∩ E) ≤ p at hb
  rwa [Measure.map_id] at hb

end CausalEraseGatesRaiseLinearAttentionRecall
