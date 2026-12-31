/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.MainFailure
public import CausalEraseGatesRaiseLinearAttentionRecall.MainBudget

/-!
# Numerical margins for the main readouts
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


variable {L u d r m s A q : ℝ}

theorem readout_budget (hu : 1 ≤ u) (hr : 10000000*u ≤ log r)
    (he : L = log r+log d) (hd : 0 < d) (hm : 0 < m) (hm' : log m ≤ L) :
    let W := m+exp (L-2000000*u)
    √(W/d)+2 ≤ √(m/d)+exp (log r/2-1000*u) ∧
    log (√(W/d)) ≤ log r/2+u := by
  have hW : log (m+exp (L-2000000*u)) ≤ L+u :=
    log_pair_budget hm (exp_pos _) (by linarith) (by rw [log_exp]; linarith)
  dsimp only
  constructor
  · rw [add_div]
    have hadd (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : √(x+y) ≤ √x+√y := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [sq_sqrt (by positivity),add_sq,sq_sqrt hx,sq_sqrt hy]
      linarith [show 0 ≤ 2*√x*√y by positivity]
    refine (add_le_add_left (hadd _ _ (by positivity) (by positivity)) 2).trans ?_
    rw [add_assoc]
    apply add_le_add_right
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_exp]
    apply log_pair_budget (by positivity) (by positivity)
    · rw [log_sqrt (by positivity),log_div (by positivity) hd.ne',log_exp]; linarith
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [log_sqrt (by positivity),log_div (by positivity) hd.ne']; linarith

theorem readout_overlap_budget {W : ℝ} (hu : 1 ≤ u) (hr : 10000000*u ≤ log r)
    (hd : 10000000*u ≤ log d) (ha : 0 < A) (ha' : log A ≤ u-log d/2)
    (hs : 0 < s) (hs' : log s ≤ u) (hW : 0 < W) (hW' : log W ≤ log r/2+u) :
    let U := exp (max (log d) (log r)/2+5*u)
    A*(U*s*W) + (2*(W+2)+W*2) ≤ exp (log r-1000*u) := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have h₁ : max (log d) (log r) ≤ log d+log r-10000000*u := max_le (by linarith) (by linarith)
  have h₂ : log (W+2) ≤ log r/2+2*u :=
    log_pair_budget hW (by positivity) (by linarith) (by linarith)
  dsimp only
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_exp]
  repeat' apply log_pair_budget (by positivity) (by positivity)
  all_goals simp (disch := positivity) only [log_mul,log_exp]; linarith

theorem readout_failure_budget (hL : 100 ≤ L) (hs : 10000*L ≤ s)
    (hm : 0 < m) (hm' : log m ≤ L)
    (hr : 0 < r) (hr' : log r ≤ L) (hd : 0 < d) (hd' : log d ≤ L)
    (hq : 0 < q) (hq' : log q ≤ -80*L) :
    m * (m * (q + (4*(r + d)*exp (-s) + 2*exp (-(20*L))))) ≤ exp (-15*L) := by
  have h₁ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have h₂ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  have h₃ : log (r+d) ≤ 2*L := log_pair_budget hr hd (by linarith) (by linarith)
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul hm.ne' (by positivity),log_mul hm.ne' (by positivity),log_exp]
  suffices h : log (q + (4*(r+d)*exp (-s) + 2*exp (-(20*L)))) ≤ -18*L by linarith
  repeat' apply log_pair_budget (by positivity) (by positivity)
  all_goals try simp (disch := positivity) only [log_mul,log_exp]
  all_goals linarith
end CausalEraseGatesRaiseLinearAttentionRecall
