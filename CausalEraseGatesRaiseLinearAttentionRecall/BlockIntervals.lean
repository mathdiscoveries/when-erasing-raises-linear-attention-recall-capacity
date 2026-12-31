/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.MainLists

/-!
# Main phase partition and deletion sizes
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


variable {m B : ℕ}

/-- Intersect the main set with a partition of the time axis into intervals.
Count discarded items by their block and offset within the block. -/
theorem block_intervals (main : Finset (Fin m)) (hb : 0 < B) :
    ∃ block : Fin m → Fin B, ∀ A : Finset (Fin B),
      (main \ (main.filter fun k => block k ∉ A)).card ≤ A.card * (m / B + 1) := by
  let w := m / B + 1
  have hw : 0 < w := Nat.succ_pos _
  have hmw : m < B*w := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)
  let block := fun i : Fin m => (⟨i.val / w, (Nat.div_lt_iff_lt_mul hw).mpr
    (i.isLt.trans hmw)⟩ : Fin B)
  refine ⟨block,fun A => ?_⟩
  have hcard : (A ×ˢ Finset.range w).card = A.card * (m / B + 1) := by
    rw [Finset.card_product,Finset.card_range]
  rw [← hcard]
  apply Finset.card_le_card_of_injOn (fun i => (block i,i.val % w))
  · intro i hi
    obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp hi
    exact Finset.mem_product.mpr ⟨by
      by_contra h
      exact hn (Finset.mem_filter.mpr ⟨hi,h⟩),
      Finset.mem_range.mpr (Nat.mod_lt _ hw)⟩
  · intro i _ j _ he
    have hq : i.val / w = j.val / w := congrArg (fun p : Fin B × ℕ => p.1.val) he
    have hr : i.val % w = j.val % w := congrArg Prod.snd he
    apply Fin.ext
    calc
      i.val = i.val % w + w * (i.val / w) := (Nat.mod_add_div _ _).symm
      _ = j.val := by rw [hq,hr,Nat.mod_add_div]
end CausalEraseGatesRaiseLinearAttentionRecall
