/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Resample

/-!
# Old-item marginal laws and sections with exceptional old samples
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory

theorem subsample_law {ι τ α : Type} [Fintype ι] [Fintype τ] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : τ → ι} (hf : Function.Injective f) :
    MeasurePreserving (fun z : ι → α => z ∘ f)
      (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : τ => μ) := by
  classical
  let : Fintype (Set.range f) := Subtype.fintype (· ∈ Set.range f)
  let e := Equiv.ofInjective f hf
  have h := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => μ) (· ∈ Set.range f)
  have h' := (measurePreserving_piCongrLeft (fun _ : Set.range f => μ) e).symm
  exact h'.comp (measurePreserving_fst.comp h)

theorem exceptional_section {ι τ α : Type} [Fintype ι] [Fintype τ] [DecidableEq ι]
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (J : Finset ι) {f : τ → ι} (hf : Function.Injective f) (hj : ∀ i, f i ∉ J)
    (A : Set (τ → α)) {E : Set (ι → α)} (hE : MeasurableSet E) {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ z : ι → α, z ∘ f ∉ A → (Measure.pi fun _ : ι => μ).real
      {x | (fun i => if i ∈ J then x i else z i) ∈ E} ≤ p) :
    (Measure.pi fun _ : ι => μ).real E ≤ (Measure.pi fun _ : τ => μ).real A + p := by
  let ν := Measure.pi fun _ : τ => μ
  let U := (fun z : ι → α => z ∘ f) ⁻¹' toMeasurable ν A
  have hs := subsample_law μ hf
  have hu : MeasurableSet U := hs.measurable (measurableSet_toMeasurable ν A)
  refine (measureReal_mono (s₂ := U ∪ (E \ U)) ?_ (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add ?_ ?_))
  · exact fun _ hx => or_iff_not_imp_left.mpr (fun hn => ⟨hx,hn⟩)
  · unfold U
    rw [measureReal_def,hs.measure_preimage (measurableSet_toMeasurable ν A).nullMeasurableSet,
      measure_toMeasurable]
    exact le_rfl
  apply section_bound μ Jᶜ (hE.diff hu) hp
  intro z
  simp only [Finset.mem_compl,ite_not]
  by_cases hz : z ∘ f ∈ A
  · have he : {x : ι → α | (fun i => if i ∈ J then x i else z i) ∈ E \ U} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      apply hx.2
      change ((fun i => if i ∈ J then x i else z i) ∘ f) ∈ toMeasurable ν A
      have heq : (fun i => if i ∈ J then x i else z i) ∘ f = z ∘ f := by
        funext i
        simp [hj i]
      exact heq.symm ▸ subset_toMeasurable ν A hz
    rwa [he,measureReal_empty]
  exact (measureReal_mono (fun _ hx => hx.1) (measure_ne_top _ _)).trans (h z hz)

end CausalEraseGatesRaiseLinearAttentionRecall
