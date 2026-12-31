/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.JointLaw
public import CausalEraseGatesRaiseLinearAttentionRecall.Subsample

/-!
# Conditional probability for a repair batch
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
variable {r d m : ℕ} [NeZero r] [NeZero d]

/-- Freeze all keys and exactly the values outside J. In particular, a
hypothesis used for all sections may constrain the keys but cannot restrict
the new values. -/
theorem repair_section (J : Finset (Fin m)) {E : Set (Sample r d m)}
    (hE : MeasurableSet E) {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ z : Sample r d m, (Measure.pi fun _ : J => spherical r).real
      {x | (fun i => ((z i).1, if hi : i ∈ J then x ⟨i,hi⟩ else (z i).2)) ∈ E} ≤ p) :
    (sampleLaw r d m).real E ≤ p := by
  let _ := spherical_probability r
  let _ := spherical_probability d
  let F (z : (Fin m → Direction d) × (Fin m → Direction r)) : Sample r d m :=
    fun i => (z.1 i,z.2 i)
  have hf : Measurable F := by unfold F; fun_prop
  have he := sample_section (m := m) (d := d) MeasurableSet.univ (hf hE) hp
  simp only [Set.compl_univ,measureReal_empty,zero_add] at he
  refine he ?_
  intro k _
  have hm : MeasurableSet {x | (k,x) ∈ F ⁻¹' E} :=
    (measurable_const (a := k) |>.prodMk measurable_id) (hf hE)
  refine section_bound (spherical r) Jᶜ hm hp ?_
  intro v
  let ν := Measure.pi fun _ : J => spherical r
  let A : Set (J → Direction r) :=
    {x | (fun i => (k i, if hi : i ∈ J then x ⟨i,hi⟩ else v i)) ∈ E}
  have hl := subsample_law (spherical r) (f := fun j : J => j.val) Subtype.val_injective
  refine (measureReal_mono (s₂ := (fun x : Fin m → Direction r => x ∘ (fun j : J => j.val)) ⁻¹'
    toMeasurable ν A) ?_ (measure_ne_top _ _)).trans ?_
  · intro x hx
    apply subset_toMeasurable
    change (fun i => (k i, if hi : i ∈ J then x i else v i)) ∈ E
    simpa [F,Finset.mem_compl] using hx
  · rw [measureReal_def, hl.measure_preimage (measurableSet_toMeasurable ν A).nullMeasurableSet,
      show (Measure.pi fun _ : J => spherical r) (toMeasurable ν A) = ν A from
        measure_toMeasurable A]
    exact h (fun i => (k i,v i))
end CausalEraseGatesRaiseLinearAttentionRecall
