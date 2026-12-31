/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Probability
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Conditioning on selected coordinates of a finite independent sample
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory

/-- Expose selected items and resample all others from an independent copy. -/
theorem coordinate_resampling {ι α : Type} [Fintype ι] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (s : Finset ι) [DecidableEq ι] :
    MeasurePreserving (fun z : (ι → α) × (ι → α) => fun i => if i ∈ s then z.1 i else z.2 i)
      ((Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : ι => μ))
      (Measure.pi fun _ : ι => μ) := by
  let f (i : ι) (x : α × α) := if i ∈ s then x.1 else x.2
  have h (i : ι) : MeasurePreserving (f i) (μ.prod μ) μ := by
    by_cases hi : i ∈ s
    · simpa [f,hi] using (measurePreserving_fst (μ := μ) (ν := μ))
    · simpa [f,hi] using (measurePreserving_snd (μ := μ) (ν := μ))
  exact (measurePreserving_pi (fun _ => μ.prod μ) (fun _ => μ) h).comp
    (measurePreserving_arrowProdEquivProdArrow α α ι (fun _ => μ) (fun _ => μ)).symm

/-- A bound on every remaining section gives the same unconditional bound. -/
theorem section_bound {ι α : Type} [Fintype ι] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (s : Finset ι) [DecidableEq ι]
    {E : Set (ι → α)} (hE : MeasurableSet E) {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ z : ι → α, (Measure.pi fun _ : ι => μ).real
      {x | (fun i => if i ∈ s then z i else x i) ∈ E} ≤ p) :
    (Measure.pi fun _ : ι => μ).real E ≤ p := by
  have hm := coordinate_resampling μ s
  rw [measureReal_def, ← hm.measure_preimage hE.nullMeasurableSet,
    Measure.prod_apply (hm.measurable hE)]
  refine (ENNReal.toReal_mono (b := ENNReal.ofReal p) ENNReal.ofReal_ne_top ?_).trans
    (ENNReal.toReal_ofReal hp).le
  apply le_trans (b := ∫⁻ _ : ι → α, ENNReal.ofReal p ∂(Measure.pi fun _ : ι => μ))
  · apply lintegral_mono
    intro z
    have hz := ENNReal.ofReal_le_ofReal (h z)
    rw [ofReal_measureReal] at hz
    exact hz
  simp

end CausalEraseGatesRaiseLinearAttentionRecall
