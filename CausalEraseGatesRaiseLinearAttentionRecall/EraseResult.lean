/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.EraseBudget

/-!
# Erase increment allowances and product bias
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


variable {L u T s d r A β E : ℝ}

theorem product_bias_budget (hL : 100 ≤ L)
    (hd : 0 < d) (hd' : log d ≤ L) (hs : 10000*L ≤ s) :
    log (4 * exp (-s/4) * ((d*(d+2)/2 + d/2*√d)*(3*√d))) ≤ -2000*L := by
  have h₂ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have h₃ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
  have h₄ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  have h₂' := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have h₅ : log (d+2) ≤ 2*L := log_pair_budget hd (by positivity) (by linarith) (by linarith)
  have h₆ : log (d*(d+2)/2 + d/2*√d) ≤ 4*L := by
    apply log_pair_budget (by positivity) (by positivity) <;>
      simp (disch := positivity) only [log_mul,log_div,log_sqrt] <;> linarith
  simp (disch := positivity) only [log_mul,log_sqrt,log_exp]
  linarith

set_option maxHeartbeats 800000 in
theorem erase_result_budget (hu : 1 ≤ u) (hd : 10000000*u ≤ log d) (hr : log d ≤ log r)
    (he : L = log r+log d) (hs : 0 < s) (hs' : log s ≤ u)
    (hE : 0 < E) (hE' : log E ≤ -6000000*u) :
    let t := exp (log r/2-20000*u)
    let c := exp (-20000*u)
    E*exp (L/2+u) + 4*(t*s) ≤ exp (L/2-10000*u) ∧
    4*(t*s) ≤ exp (log r/2-10000*u) ∧
    4*(c*s+2) ≤ exp (log d/2-10000*u) ∧
    exp (log r/2+10*u)*E + 4*(t*s+E) ≤ exp (log r/2-10000*u) := by
  intro t c
  have h₂ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have h₄ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  have ht : log (t*s) ≤ log r/2-19000*u := by
    unfold t
    rw [log_mul (by positivity) hs.ne',log_exp]; linarith
  have hc : log (c*s) ≤ -19000*u := by
    unfold c
    rw [log_mul (by positivity) hs.ne',log_exp]; linarith
  have ht₀ : 0 < t := exp_pos _
  have hc₀ : 0 < c := exp_pos _
  have h₁ : log (t*s+E) ≤ log r/2-18000*u :=
    log_pair_budget (by positivity) hE (by linarith) (by linarith)
  have h₃ : log (c*s+2) ≤ 2*u :=
    log_pair_budget (by positivity) (by positivity) (by linarith) (by linarith)
  rw [log_mul ht₀.ne' hs.ne'] at ht
  refine ⟨?_,?_,?_,?_⟩ <;>
    apply (log_le_log_iff (by positivity) (by positivity)).mp <;> rw [log_exp]
  all_goals repeat' apply log_pair_budget (by positivity) (by positivity)
  all_goals simp (disch := positivity) only [log_mul,log_exp]; linarith

variable {C : ℝ}

set_option maxHeartbeats 800000 in
/-- The fresh and old query terms in the score test are estimated
separately before adding the carried write noise. -/
theorem erase_score_budget (hu : 1 ≤ u) (hd : 10000000*u ≤ log d) (hd' : log d ≤ L)
    (hd₀ : 0 < d) (ht : 0 < T) (ht' : log T ≤ L) (hs : 0 < s) (hs' : log s ≤ u)
    (ha : 0 < A) (ha' : log A ≤ u-log d/2)
    (hb : 0 < β) (hb' : log β ≤ -14000000*u)
    (hE : 0 < E) (hE' : log E ≤ -6000000*u)
    (hc : 0 < C) (hc' : log C ≤ -2000*L) :
    let a := exp (log d/2-20000*u)
    let U := exp (log d/2+u)
    let c := exp (-20000*u)
    let e := 4*(c*s+2*A+E)
    A*(E*U) + 2*β*(A*U) + e ≤ exp (-10000*u) ∧
    a*A*s + 2*T*U*(d*C) + e ≤ exp (-10000*u) := by
  intro a U c e
  have h₂ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have h₄ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  have hc₀ : 0 < c := exp_pos _
  have he : log e ≤ -15000*u := by
    unfold e
    rw [log_mul (by positivity) (by positivity),add_comm,← le_sub_iff_add_le]
    repeat' apply log_pair_budget (by positivity) (by positivity)
    · rw [log_mul hc₀.ne' hs.ne']
      unfold c
      rw [log_exp]; linarith
    · rw [log_mul (by positivity) ha.ne']; linarith
    · linarith
  have he' : 0 < e := by unfold e; positivity
  unfold a U
  constructor <;> apply (log_le_log_iff (by positivity) (by positivity)).mp <;> rw [log_exp]
  all_goals repeat' apply log_pair_budget (by positivity) (by positivity)
  all_goals try simp (disch := positivity) only [log_mul,log_exp]
  all_goals linarith
end CausalEraseGatesRaiseLinearAttentionRecall
