/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Resample

/-!
# Simultaneous bounds with coefficients fixed before each sample
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
variable {m : ℕ} {α β : Type} [MeasurableSpace α]

/-- Resample only the current pair. The parameter can depend on all the other pairs. -/
theorem fresh_section (μ : Measure α) [IsProbabilityMeasure μ]
    (i : Fin m) (F : (Fin m → α) → β)
    (hF : ∀ x y, (∀ j, j ≠ i → x j = y j) → F x = F y)
    (B : β → Set α) (hB : ∀ b, MeasurableSet (B b))
    (hE : MeasurableSet {x | x i ∈ B (F x)})
    {p : ℝ} (hp : 0 ≤ p) (h : ∀ z, μ.real (B (F z)) ≤ p) :
    (Measure.pi fun _ : Fin m => μ).real {x | x i ∈ B (F x)} ≤ p := by
  refine section_bound μ (Finset.univ.erase i) hE hp fun z => ?_
  have eq : {x : Fin m → α | (fun j => if j ∈ Finset.univ.erase i then z j else x j) ∈
      {y | y i ∈ B (F y)}} = Function.eval i ⁻¹' B (F z) := by
    ext x
    have he : F (fun j => if j ∈ Finset.univ.erase i then z j else x j) = F z :=
      hF _ _ fun j hj => by simp [hj]
    simp only [Set.mem_ofPred_eq, he, Finset.notMem_erase, ite_false,Set.mem_preimage]
  rw [eq,measureReal_def,(measurePreserving_eval (fun _ : Fin m => μ) i).measure_preimage
    (hB _).nullMeasurableSet]
  exact h z

/-- Apply a common bound at every time without requiring independence of the failures. -/
theorem adaptive_union (μ : Measure α) [IsProbabilityMeasure μ]
    (F : Fin m → (Fin m → α) → β)
    (hF : ∀ i x y, (∀ j, j < i → x j = y j) → F i x = F i y)
    (B : Fin m → β → Set α) (hB : ∀ i b, MeasurableSet (B i b))
    (hE : ∀ i, MeasurableSet {x | x i ∈ B i (F i x)})
    {p : ℝ} (hp : 0 ≤ p) (h : ∀ i z, μ.real (B i (F i z)) ≤ p) :
    (Measure.pi fun _ : Fin m => μ).real {x | ∃ i, x i ∈ B i (F i x)} ≤ m*p := by
  let E (i : Fin m) := {x | x i ∈ B i (F i x)}
  have hi (i) : (Measure.pi fun _ : Fin m => μ).real (E i) ≤ p :=
    fresh_section μ i (F i) (fun x y e => hF i x y fun j hj => e j hj.ne)
      (B i) (hB i) (hE i) hp (h i)
  rw [show {x | ∃ i, x i ∈ B i (F i x)} = ⋃ i, E i by ext; simp [E]]
  refine (measureReal_iUnion_fintype_le E).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)

end CausalEraseGatesRaiseLinearAttentionRecall
