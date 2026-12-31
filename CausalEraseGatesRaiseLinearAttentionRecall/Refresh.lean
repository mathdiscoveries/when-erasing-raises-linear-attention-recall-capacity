/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Resample
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Resampling an increment in a product law
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
  (μ : Measure α) [IsProbabilityMeasure μ]

/-- Write an expectation as an average of one-coordinate expectations. -/
theorem integral_refresh (i : ι) {f : (ι → α) → ℝ}
    (hf : Integrable f (Measure.pi fun _ : ι => μ)) :
    (∫ x, f x ∂(Measure.pi fun _ : ι => μ)) =
      ∫ x, ∫ t, f (Function.update x i t) ∂μ ∂(Measure.pi fun _ : ι => μ) := by
  let ν := Measure.pi fun _ : ι => μ
  let g (z : (ι → α) × α) := Function.update z.1 i z.2
  let r (z : (ι → α) × (ι → α)) := (z.1, z.2 i)
  have hr : MeasurePreserving r (ν.prod ν) (ν.prod μ) :=
    (MeasurePreserving.id ν).prod (measurePreserving_eval (fun _ : ι => μ) i)
  have hg : Measurable g := by
    refine Measurable.of_eval fun j => ?_
    by_cases hj : j = i
    · subst j
      simp [g]
      exact measurable_snd
    simp [g,hj]
    fun_prop
  have hg' : MeasurePreserving g (ν.prod μ) ν := by
    refine ⟨hg,?_⟩
    rw [← hr.map_eq,Measure.map_map hg hr.measurable]
    have he : g ∘ r = fun z : (ι → α) × (ι → α) =>
        fun j => if j ∈ Finset.univ.erase i then z.1 j else z.2 j := by
      ext z j
      by_cases hj : j = i <;> simp [g,r,hj]
    rw [he]
    exact (coordinate_resampling μ _).map_eq
  have eq := integral_map hg.aemeasurable
    (show AEStronglyMeasurable f ((ν.prod μ).map g) by rw [hg'.map_eq]; exact hf.1)
  rw [hg'.map_eq] at eq
  exact eq.trans (integral_prod _ (hg'.integrable_comp_of_integrable hf))

end CausalEraseGatesRaiseLinearAttentionRecall
