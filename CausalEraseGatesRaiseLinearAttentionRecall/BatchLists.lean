/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Epochs
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.TakeDrop

/-!
# Chronological lists and arrival times for the repair epochs
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real



variable {E m n₀ : ℕ} {T : ℕ → ℕ}

theorem batch_lists (hs : n₀ + ∑ i ∈ Finset.range E, T i = m) :
    ∃ p l : ℕ → List (Fin m), p E = List.finRange m ∧
      (p 0).length = n₀ ∧ (∀ n, (p n).Nodup) ∧
      (∀ n, p (n+1) = p n ++ l n) ∧
      (∀ n, (l n).Nodup) ∧
      (∀ n, ∀ i ∈ l n, ∀ j ∈ p n, j < i) ∧
      ∀ n, n < E → (l n).length = T n := by
  let b := fun n => n₀ + ∑ i ∈ Finset.range n, T i
  let q := List.finRange m
  let p := fun n => q.take (b n)
  let l := fun n => (q.drop (b n)).take (T n)
  have he (n) : b (n+1) = b n + T n := by simp [b,Finset.sum_range_succ,add_assoc]
  have ha (n) : p (n+1) = p n ++ l n := by
    suffices p (n+1) ++ q.drop (b (n+1)) = (p n ++ l n) ++ q.drop (b (n+1))
      from List.append_cancel_right this
    unfold p l
    rw [List.append_assoc,he,List.drop_take_append_drop,List.take_append_drop,
      List.take_append_drop]
  have hp (n) : (p n).Nodup := (List.nodup_finRange m).take
  have hq : q.length = m := List.length_finRange
  have hm : b E = m := hs
  have hb : Monotone b := monotone_nat_of_le_succ fun n => by rw [he]; omega
  refine ⟨p,l,?_,?_,hp,ha,?_,?_,?_⟩
  · unfold p
    rw [hm,List.take_of_length_le hq.le]
  · have h₁ : b 0 ≤ m := (hb (Nat.zero_le E)).trans_eq hm
    unfold p
    rw [List.length_take,hq,min_eq_left h₁]
    simp [b]
  · intro n
    have hh := hp (n+1)
    rw [ha] at hh
    exact (List.nodup_append.mp hh).2.1
  · intro n i hi j hj
    have hh : (p (n+1)).Pairwise (· < ·) := (List.sortedLT_finRange m).pairwise.take
    rw [ha] at hh
    exact (List.pairwise_append.mp hh).2.2 j hj i hi
  · intro n hn
    have h₁ := (hb (show n+1 ≤ E from hn)).trans_eq hm
    rw [he] at h₁
    unfold l
    rw [List.length_take,List.length_drop,hq,min_eq_left (by omega)]

theorem batch_labels (p l : ℕ → List (Fin m)) (he : p E = List.finRange m)
    (ha : ∀ n, p (n+1) = p n ++ l n) (hs : ∀ n, ∀ i ∈ l n, ∀ j ∈ p n, j < i) :
    ∃ a : Fin m → ℕ, (∀ i, a i ≤ E) ∧
      (∀ n i, i ∈ (p n).toFinset ↔ a i ≤ n) ∧
      (∀ n i, i ∈ (l n).toFinset ↔ a i = n+1) ∧
      ∀ i, i ∈ (p 0).toFinset ↔ a i = 0 := by
  have h (i : Fin m) : ∃ n, i ∈ p n := ⟨E,by rw [he]; simp⟩
  let a := fun i => Nat.find (h i)
  have hm (i : Fin m) : Monotone (fun n => i ∈ p n) :=
    monotone_nat_of_le_succ fun n hi => by rw [ha]; exact List.mem_append_left _ hi
  have hp (n i) : i ∈ (p n).toFinset ↔ a i ≤ n := by
    rw [List.mem_toFinset]
    exact ⟨Nat.find_min' (h i),fun hh => hm i hh (Nat.find_spec (h i))⟩
  refine ⟨a,fun i => (hp E i).mp (by simp [he]),hp,?_,fun i => by rw [hp,Nat.le_zero]⟩
  intro n i
  have ht := hp (n+1) i
  rw [List.mem_toFinset,ha,List.mem_append,← List.mem_toFinset, hp n i] at ht
  rw [List.mem_toFinset]
  constructor
  · intro hi
    have hh : ¬ a i ≤ n := fun h₀ => lt_irrefl i
      (hs n i hi i (List.mem_toFinset.mp ((hp n i).mpr h₀)))
    have hu := ht.mp (Or.inr hi)
    omega
  · intro hi
    exact (ht.mpr hi.le).resolve_left (by omega)

end CausalEraseGatesRaiseLinearAttentionRecall
