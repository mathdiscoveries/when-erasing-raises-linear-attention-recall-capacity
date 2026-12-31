/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Stopped
public import CausalEraseGatesRaiseLinearAttentionRecall.NoStop
public import CausalEraseGatesRaiseLinearAttentionRecall.LatePair

/-!
# Frobenius deviation after deleting prescribed blocks
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
variable {r d m : ℕ} [NeZero r] [NeZero d]

/-- Frobenius part of H1 for a fixed subset, centred at the actual number of writes. -/
theorem main_frobenius (I : Finset (Fin m)) (hm : (m:ℝ) ≤ (r:ℝ)*d)
    {a s : ℝ} (ha : 0 < a) (hv : (m:ℝ)*8 ≤ (a/4)^2) (hs : a*s ≤ m) :
    (sampleLaw r d m).real {x |
      let B := ∑ i ∈ I, vecMulVec (x i).2.val (x i).1.val
      a*s ≤ |(Bᵀ*B).trace - (I.card:ℝ)|} ≤
      ((m:ℝ)+1) * ((exp (1-s) + m * (2 * (√2 * exp (-(a/16))))) * exp (5/16)) := by
  let _ := spherical_probability r
  let _ := spherical_probability d
  let _ : IsProbabilityMeasure (sampleLaw r d m) := by unfold sampleLaw; infer_instance
  let P (x : Sample r d m) (t : ℕ) := ‖crossSum I t x‖ < a*s
  have ht (t) (h : t ∈ Finset.range (m+1)) :
      (sampleLaw r d m).real {x | ¬ P x t} ≤
        (exp (1-s) + m * (2 * (√2 * exp (-(a/16))))) * exp (5/16) := by
    simpa only [P,not_lt] using crossSum_tail I t
      (Nat.le_of_lt_succ (Finset.mem_range.mp h)) hm ha hv s
  have hb := bad_family (sampleLaw r d m) _ P ht
  rw [Finset.card_range,Nat.cast_add,Nat.cast_one] at hb
  refine (measureReal_mono ?_).trans hb
  intro x hx h
  have he (t) (ht : t ≤ m) : ‖crossSum I t x‖ < a*s :=
    h t (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
  have heq := no_stop I x (fun t ht => (he t ht).le.trans hs) m le_rfl
  have hi : I.filter (fun i => i.val < m) = I := Finset.filter_true_of_mem (fun i _ => i.isLt)
  simp only [retainedSum,hi] at heq
  simp only [Set.mem_ofPred_eq,heq,add_sub_cancel_left] at hx
  exact (he m le_rfl).not_ge (by rwa [Real.norm_eq_abs])
end CausalEraseGatesRaiseLinearAttentionRecall
