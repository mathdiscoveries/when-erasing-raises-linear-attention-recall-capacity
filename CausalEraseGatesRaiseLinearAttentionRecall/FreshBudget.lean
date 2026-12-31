/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.NoiseBudget

/-!
# Bounds for fresh observations and their failure probabilities
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


variable {u L r d s m t F H : ℝ}

/-- Shared allowance for querying a correction matrix with a fresh
key or a fresh value. F denotes its squared Frobenius norm. -/
theorem fresh_repair_energy (hu : 1 ≤ u) (hd : 0 < d) (he : L = log r+log d)
    (hs : 0 < s) (hs' : log s ≤ u)
    (hf : 0 ≤ F) (hf' : √F ≤ exp (L/2-250000*u))
    (hh' : H ≤ exp (L/2-100000*u)) :
    F/d + s*(H*√F)/d ≤ exp (log r-100000*u) := by
  have hF : F ≤ exp (L/2-250000*u)^2 := by
    simpa only [sq_sqrt hf] using pow_le_pow_left₀ (sqrt_nonneg _) hf' 2
  refine le_trans (b := exp (L/2-250000*u)^2/d +
    s*(exp (L/2-100000*u)*exp (L/2-250000*u))/d) (by gcongr) ?_
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_exp]
  apply log_pair_budget (by positivity) (by positivity) <;>
    simp (disch := positivity) only [log_div,log_mul,log_pow,Nat.cast_ofNat,log_exp] <;>
    linarith

theorem fresh_repair_tests (hu : 1 ≤ u) (hd : 0 < d) (hr : 0 < r)
    (hs : 0 < s) (hs' : log s ≤ u) :
    let C := exp (log r-100000*u)
    let B := exp (log d-100000*u)
    let a := exp (-15000*u)
    2*C*(s/2) ≤ r*a^2 ∧ √(s/d)*√B ≤ a := by
  dsimp only
  constructor <;> apply (log_le_log_iff (by positivity) (by positivity)).mp <;>
    simp (disch := positivity) only [log_div,log_mul,log_sqrt,log_pow,Nat.cast_ofNat,log_exp] <;>
    linarith

/-- Union bound for (3.7), with a smaller exponent than the one
used on the repair matrices. -/
theorem fresh_failure_budget {b : ℝ} (hL : 100 ≤ L) (hs : 10000*L ≤ s)
    (hm : 0 < m) (hm' : log m ≤ L) (ht : t ≤ m) (hb : 2.2*L ≤ b) :
    t*(4*exp (-s/4) + 4*exp (-s/4)) + m*(m*(2*exp (-b))) ≤ exp (-L/10) := by
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_right ht (by positivity)) le_rfl) ?_
  have h₂ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have h₄ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  rw [← two_mul]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_exp]
  apply log_pair_budget (by positivity) (by positivity) <;>
    simp (disch := positivity) only [log_mul,log_exp] <;> linarith
end CausalEraseGatesRaiseLinearAttentionRecall
