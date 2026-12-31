/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Dynamics
public import Mathlib.Data.List.NodupEquivFin

/-!
# Indexing an erase epoch by the original observation times
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix
variable {d r m : ℕ} {J : Finset (Fin m)} {l : List (Fin m)}

theorem batch_split (hl : l.Nodup) (hj : l.toFinset = J) (i : J) :
    let L := l.take (l.idxOf i.val)
    let R := l.drop (l.idxOf i.val + 1)
    l = L ++ i.val :: R ∧ (L ++ R).Nodup ∧ i.val ∉ L ++ R ∧ (L ++ R).toFinset ⊆ J := by
  intro L R
  have hi := List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp (hj.symm ▸ i.property : i.val ∈ l.toFinset))
  have he : l = L ++ i.val :: R := by
    have h := List.take_append_drop (l.idxOf i.val) l
    rw [List.drop_eq_getElem_cons hi,List.getElem_idxOf hi] at h
    exact h.symm
  have hn := List.nodup_cons.mp (List.nodup_middle.mp (he ▸ hl : (L ++ i.val :: R).Nodup))
  refine ⟨he,hn.2,hn.1,?_⟩
  intro t ht
  rw [← hj,he]
  simp only [List.mem_toFinset,List.mem_append,List.mem_cons] at ht ⊢
  exact ht.imp_right Or.inr

/-- Index fresh writes by their times in the batch to match the
independent-value tests. Each suffix starts after the corresponding write. -/
theorem batch_dynamics (hl : l.Nodup) (hj : l.toFinset = J) (x : Sample r d m)
    (b : Fin m → ℝ) (S : Matrix (Fin r) (Fin d) ℝ) :
    let X := fun t => 1 - b t • vecMulVec (x t).1.val (x t).1.val
    let P := fun t : J => ((l.drop (l.idxOf t.val + 1)).map X).prod
    let k := fun t : J => ((P t)ᵀ).toEuclideanLin (x t.val).1.val
    l.foldl (fun M t => M * X t + (4:ℝ) • vecMulVec (x t).2.val (x t).1.val) S =
      S * (l.map X).prod + (4:ℝ) • ∑ t : J, vecMulVec (x t.val).2.val (k t).ofLp := by
  intro X P k
  have hm (t) : t ∈ l ↔ t ∈ J := by rw [← hj,List.mem_toFinset]
  let e : Fin l.length ≃ J :=
    (List.Nodup.getEquiv l hl).trans (Equiv.subtypeEquivRight hm)
  refine (erase_dynamics S (fun t => (x t).1) (fun t => (x t).2) b l).trans ?_
  dsimp only
  congr 2
  refine Fintype.sum_equiv e _ _ fun i => ?_
  have ht : (e i).val = l[i.val] := rfl
  have hi : l.idxOf (e i).val = i.val := by rw [ht,hl.idxOf_getElem]
  have hk : (k (e i)).ofLp = (x l[i.val]).1.val ᵥ* ((l.drop (i.val+1)).map X).prod := by
    change (P (e i))ᵀ *ᵥ (x (e i).val).1.val = _
    rw [mulVec_transpose]
    unfold P
    rw [hi,ht]
  rw [hk,ht]
end CausalEraseGatesRaiseLinearAttentionRecall
