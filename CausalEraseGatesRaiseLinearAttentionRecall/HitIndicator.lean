/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.DangerList

/-!
# Counting and evaluating a distinguished term in a batch
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


variable {m : ℕ} (J : Finset (Fin m)) (L : J → Finset (Fin m))

theorem hit_count (p : Fin m) (I : Finset (Fin m))
    (h : ∀ i, p ∈ L i → i.val ∈ I) :
    (Finset.univ.filter fun i => p ∈ L i).card ≤ I.card := by
  apply Finset.card_le_card_of_injOn Subtype.val
  · exact fun i hi => h i (Finset.mem_filter.mp hi).2
  exact Subtype.val_injective.injOn

theorem hit_indicator (p l : Fin m) (P : Prop) [Decidable P]
    (h : ∀ i : J, i.val = l → (p ∈ L i ↔ P)) (hj : P → l ∈ J) :
    (∑ i : J, (if i.val = l then (1:ℝ) else 0) *
      (if p ∈ L i then 1 else 0)) = if P then 1 else 0 := by
  by_cases hl : l ∈ J
  · rw [Finset.sum_eq_single (⟨l,hl⟩ : J)]
    · simp [h ⟨l,hl⟩ rfl]
    · intro i _ hi
      simp [show i.val ≠ l from fun he => hi (Subtype.ext he)]
    simp
  rw [ite_eq_right (mt hj hl)]
  exact Finset.sum_eq_zero fun i _ => by
    simp [show i.val ≠ l from fun he => hl (he ▸ i.property : l ∈ J)]

end CausalEraseGatesRaiseLinearAttentionRecall
