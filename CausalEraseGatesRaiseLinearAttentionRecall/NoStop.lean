/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.CrossSum

/-!
# Removal of the cutoff for the main phase
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
variable {r d m : ℕ}

/-- On simultaneous control of the cross terms no cutoff can change a write. -/
theorem no_stop (I : Finset (Fin m)) (x : Sample r d m)
    (h : ∀ t ≤ m, ‖crossSum I t x‖ ≤ (m:ℝ)) (t : ℕ) (ht : t ≤ m) :
    let B := retainedSum I t x
    (Bᵀ*B).trace = ((I.filter fun j => j.val < t).card:ℝ) + crossSum I t x := by
  induction t with
  | zero => simp [retainedSum,crossSum]
  | succ t ih =>
    let i : Fin m := ⟨t,ht⟩
    let J := I.filter fun j => j.val < i.val
    let B := retainedSum I i.val x
    have he : (Bᵀ*B).trace = (J.card:ℝ) + crossSum I i.val x := ih (by omega)
    have hc : (J.card:ℝ) ≤ (m:ℝ) := by
      exact_mod_cast (Finset.card_le_univ J).trans (by simp)
    have hs := h i.val (by exact i.isLt.le)
    have hb : cutSum I i.val x = B := by
      refine ite_eq_left ?_
      change (Bᵀ*B).trace ≤ _
      rw [Real.norm_eq_abs] at hs
      linarith [(le_abs_self _).trans hs]
    have hx := crossSum_step I x i (x i)
    rw [Function.update_eq_self,hb] at hx
    change ((retainedSum I (i.val+1) x)ᵀ * retainedSum I (i.val+1) x).trace =
      ((I.filter fun j => j.val < i.val+1).card:ℝ) + crossSum I (i.val+1) x
    rw [hx]
    unfold retainedSum
    rw [before_insert]
    by_cases hi : i ∈ I
    · rw [ite_eq_left hi,ite_eq_left hi,Finset.card_insert_of_notMem (by simp),
        Finset.sum_insert (by simp),add_comm (vecMulVec _ _),Nat.cast_add,Nat.cast_one]
      change ((B+_)ᵀ*(B+_)).trace = (J.card:ℝ) + 1 + _
      rw [frobenius_step B (x i),he]
      ring
    rw [ite_eq_right hi,ite_eq_right hi]
    simpa [B,J,retainedSum] using he
end CausalEraseGatesRaiseLinearAttentionRecall
