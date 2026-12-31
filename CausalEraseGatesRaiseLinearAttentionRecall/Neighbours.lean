/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Crossing

/-!
# A covering argument for the neighbour graph of residual directions
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real



variable {m q : ℕ}

theorem cover_centres (s : Finset (Fin m)) (R : Fin m → Fin m → Prop)
    [DecidableRel R] (q : ℕ) :
    ∃ t ⊆ s, ∃ D ⊆ s, q*t.card ≤ D.card ∧
      (∀ j ∈ D, ∃ i ∈ t, R i j) ∧
      ∀ i ∈ s, ((s \ D).filter (R i)).card ≤ q := by
  classical
  let U (t : Finset (Fin m)) := s.filter fun j => ∃ i ∈ t, R i j
  obtain ⟨t,ht,hmax⟩ := s.powerset.exists_max_image
    (fun t => ((U t).card:ℤ) - ↑(q*t.card)) (⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩)
  have hts := Finset.mem_powerset.mp ht
  refine ⟨t,hts,U t,Finset.filter_subset _ _,?_,
    fun j hj => (Finset.mem_filter.mp hj).2,?_⟩
  · have h := hmax ∅ (by simp)
    simp [U] at h ⊢
    omega
  intro i hi
  have h := hmax (insert i t) (Finset.mem_powerset.mpr (Finset.insert_subset hi hts))
  have hb := Nat.mul_le_mul_left q (Finset.card_insert_le i t)
  rw [Nat.mul_add,mul_one] at hb
  have hu : U (insert i t) = U t ∪ ((s \ U t).filter (R i)) := by
    ext j
    simp only [U,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_union,Finset.mem_insert]
    grind
  rw [hu,Finset.card_union_of_disjoint (Finset.disjoint_left.mpr (by
    intro j hj hj'
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj').1).2 hj))] at h
  omega

theorem sparse_neighbours (s : Finset (Fin m)) (R : Fin m → Fin m → Prop)
    [DecidableRel R] (hsym : ∀ i j, R i j ↔ R j i) (hq : 0 < q)
    (h : ∀ t ⊆ s, ∀ D ⊆ s, q*t.card ≤ D.card →
      (∀ j ∈ D, ∃ i ∈ t, R i j) → 4*D.card ≤ s.card) :
    ∃ g ⊆ s, s.card ≤ 2*g.card ∧ ∀ i ∈ g, (s.filter (R i)).card ≤ 4*q := by
  obtain ⟨t,ht,D,hD,hc,hr,hl⟩ := cover_centres s R q
  have hsize := h t ht D hD hc hr
  let u := s \ D
  let b := u.filter fun i => 4*q < (s.filter (R i)).card
  have hp : b.card * (4*q) ≤ s.card*q := calc
    _ = ∑ _i ∈ b, 4*q := by simp
    _ ≤ ∑ i ∈ b, (s.filter (R i)).card :=
      Finset.sum_le_sum fun _ hi => (Finset.mem_filter.mp hi).2.le
    _ ≤ ∑ i ∈ u, (s.filter (R i)).card :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = ∑ i ∈ u, ∑ j ∈ s, if R i j then 1 else (0:ℕ) := by simp
    _ = ∑ j ∈ s, (u.filter (R j)).card := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp_rw [show ∀ i, R i j = R j i from fun i => propext (hsym i j)]
      simp
    _ ≤ ∑ _j ∈ s, q := Finset.sum_le_sum hl
    _ = _ := by simp
  rw [← Nat.mul_assoc] at hp
  have hb := Nat.le_of_mul_le_mul_right hp hq
  have hu : u.card + D.card = s.card := Finset.card_sdiff_add_card_eq_card hD
  refine ⟨u \ b,Finset.Subset.trans Finset.sdiff_subset Finset.sdiff_subset,?_,?_⟩
  · have he : (u \ b).card + b.card = u.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    omega
  intro i hi
  exact le_of_not_gt fun hi' => (Finset.mem_sdiff.mp hi).2
    (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1,hi'⟩)

end CausalEraseGatesRaiseLinearAttentionRecall
