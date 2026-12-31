/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.DangerList

/-!
# Measurability of the list rules
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
variable {α : Type} [MeasurableSpace α] {r m : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin r)

/-- Express any property of a finite selection through membership tests. -/
theorem measurable_selection {ι : Type} [Fintype ι] (L : α → Finset ι)
    (hm : ∀ i, MeasurableSet {x | i ∈ L x}) (p : Finset ι → Prop) :
    MeasurableSet {x | p (L x)} := by
  classical
  have he (s : Finset ι) : MeasurableSet {x | L x = s} := by
    have eq : {x | L x = s} = ⋂ i, {x | i ∈ L x ↔ i ∈ s} := by
      ext x
      simp only [Set.mem_ofPred_eq,Set.mem_iInter,Finset.ext_iff]
    rw [eq]
    refine MeasurableSet.iInter fun i => ?_
    by_cases h : i ∈ s
    · simpa [h] using hm i
    · simpa [h,Set.compl_ofPred] using (hm i).compl
  have eq : {x | p (L x)} = ⋃ s, ⋃ _ : p s, {x | L x = s} := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion]
    exact ⟨fun hx => ⟨L x,hx,rfl⟩,fun ⟨s,hs,hx⟩ => hx.symm ▸ hs⟩
  rw [eq]
  exact MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ => he s

/-- Joint measurability in the earlier history and the new value. -/
theorem danger_measurable (D : ℕ) (I : Finset (Fin m)) {w : α → Fin m → V}
    {v : α → Direction r} (hw : ∀ j, Measurable (fun x => w x j)) (hv : Measurable v)
    (C τ : ℝ) (i : Fin m) :
    MeasurableSet {x | i ∈ dangerList D I (w x) C τ (v x)} := by
  let L (x : α) := I.filter fun j => ‖w x j‖^2 ≤ C ∧ τ ≤ ⟪w x j,(v x).val⟫_ℝ
  refine measurable_selection L ?_ (fun s => i ∈ if s.card ≤ D then s else ∅)
  intro j
  by_cases h : j ∈ I
  · have hi : Continuous (fun p : V × Direction r => ⟪p.1,p.2.val⟫_ℝ) := by fun_prop
    simp only [L,Finset.mem_filter,h,true_and]
    exact (measurableSet_le ((hw j).norm.pow_const 2) measurable_const).inter
      (measurableSet_le measurable_const (hi.measurable.comp ((hw j).prodMk hv)))
  · simp [L,h]

end CausalEraseGatesRaiseLinearAttentionRecall
