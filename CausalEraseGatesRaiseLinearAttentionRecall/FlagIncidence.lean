/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.DangerList

/-!
# Counting the flagged pairs in an erase repair
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open scoped InnerProductSpace RealInnerProductSpace
variable {r m D : ℕ} (I J : Finset (Fin m))
    (w : Fin m → EuclideanSpace ℝ (Fin r)) (v : Fin m → Direction r)
    (C τ : ℝ)
local notation "L" => (fun j => dangerList D I w C τ (v j))
local notation "B" => (Finset.filter (fun p => Prod.fst p ∈ L (Prod.snd p)) (Finset.product I J))

theorem flag_total :
    ((B).card:ℝ) = ∑ j ∈ J, ((L j).card:ℝ) := by
  have he (j) : I.filter (fun i => i ∈ L j) = L j := by
    ext i
    exact Finset.mem_filter.trans (and_iff_right_of_imp (fun h => (danger_mem h).1))
  rw [show I.product J = I ×ˢ J from rfl,Finset.card_eq_sum_ones,Finset.sum_filter,Finset.sum_product,Finset.sum_comm]
  simp only [← Finset.sum_filter,he,Finset.sum_const,smul_eq_mul,mul_one, Nat.cast_sum]

theorem flag_incidence
    (hi : ∀ i ∈ I, (J.filter fun j => τ ≤ ⟪w i,(v j).val⟫_ℝ).card < D)
    (hj : ∀ j ∈ J, (I.filter fun i => τ ≤ ⟪w i,(v j).val⟫_ℝ).card < D)
    (hw : ∀ i ∈ I, ‖w i‖^2 ≤ C) :
    (∀ i, ((B).filter fun p => p.1 = i).card ≤ D) ∧
    (∀ j, ((B).filter fun p => p.2 = j).card ≤ D) ∧
    (∀ i j, (i,j) ∈ B ↔ i ∈ I ∧ j ∈ J ∧ τ ≤ ⟪w i,(v j).val⟫_ℝ) := by
  have he (i j) : (i,j) ∈ B ↔ i ∈ I ∧ j ∈ J ∧ τ ≤ ⟪w i,(v j).val⟫_ℝ := by
    by_cases h : j ∈ J
    · simp [h,danger_complete (w := w) (v := v j) (C := C) (hj j h).le hw]
    simp [h]
  refine ⟨fun i => ?_,fun j => ?_,he⟩
  · let A := J.filter fun j => τ ≤ ⟪w i,(v j).val⟫_ℝ
    by_cases h : i ∈ I
    · have hs : (B).filter (fun p => p.1 = i) ⊆ ({i} : Finset _) ×ˢ A := by
        rintro ⟨a,b⟩ hp
        obtain ⟨ht,rfl⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_product.mpr ⟨by simp,Finset.mem_filter.mpr ((he _ _).mp ht).2⟩
      exact (Finset.card_le_card hs).trans (by simpa [A] using (hi i h).le)
    have hs : (B).filter (fun p => p.1 = i) = ∅ := by
      ext ⟨a,b⟩
      simp
      grind
    rw [hs, Finset.card_empty]; exact Nat.zero_le _
  let A := I.filter fun i => τ ≤ ⟪w i,(v j).val⟫_ℝ
  by_cases h : j ∈ J
  · have hs : (B).filter (fun p => p.2 = j) ⊆ A ×ˢ ({j} : Finset _) := by
      rintro ⟨a,b⟩ hp
      obtain ⟨ht,rfl⟩ := Finset.mem_filter.mp hp
      obtain ⟨ha,_,hb⟩ := (he _ _).mp ht
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨ha,hb⟩,by simp⟩
    exact (Finset.card_le_card hs).trans (by simpa [A] using (hj j h).le)
  have hs : (B).filter (fun p => p.2 = j) = ∅ := by
    ext ⟨a,b⟩
    simp
    grind
  rw [hs, Finset.card_empty]; exact Nat.zero_le _
end CausalEraseGatesRaiseLinearAttentionRecall
