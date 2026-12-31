/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.StageBudget

/-!
# Operator, fresh energy and overlap bounds for the evolving memory
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


variable {L u δ m d r n s F H : ℝ}

theorem stage_energy (hu : 1 ≤ u) (ht : exp (-u) ≤ δ/100)
    (hd : 10000000*u ≤ log d) (hr : 10000000*u ≤ log r)
    (he : L = log r+log d) (hm : 0 < m) (hm' : L-u ≤ log m)
    (hs : 0 < s) (hs' : log s ≤ u)
    (hf : √F ≤ exp (L/2+u)) (hf' : F ≤ (1+δ/400)*m)
    (ho : H ≤ exp (max (log d) (log r)/2+10*u)) :
    F+s*(H*√F) ≤ (1+δ/200)*m := by
  have h : s*(exp (max (log d) (log r)/2+10*u)*exp (L/2+u)) ≤ exp (-u)/4*m := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    simp (disch := positivity) only [log_mul,log_exp,log_div]
    have h' : max (log d) (log r) ≤ L-10000000*u := max_le (by linarith) (by linarith)
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  have h' := mul_le_mul_of_nonneg_left (mul_le_mul ho hf (sqrt_nonneg _) (exp_pos _).le) hs.le
  linarith [mul_le_mul_of_nonneg_right ht hm.le]

theorem stage_operator (hu : 1 ≤ u) (hn : n ≤ exp u) :
    exp (L/2+6*u)+n*exp (L/2-10000*u) ≤ exp (L/2+10*u) := by
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hn (exp_pos _).le)).trans ?_
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_exp]
  apply log_pair_budget (by positivity) (by positivity)
  · rw [log_exp]; linarith
  rw [log_mul (by positivity) (by positivity),log_exp,log_exp]; linarith

theorem stage_overlap (hu : 1 ≤ u) (hn : n ≤ exp u)
    (hd : 0 < d) (hm : 0 < m) (hm' : log m ≤ log r+log d) :
    let a := n*exp (log r/2-10000*u)
    let b := √(m/d)+exp (log r/2-1000*u)
    0 ≤ n → exp (log r-1000*u) + (a*(b+a)+b*a) ≤ exp (log r-50*u) := by
  intro a b hn'
  let c := exp u*exp (log r/2-10000*u)
  have ha : a ≤ c := mul_le_mul_of_nonneg_right hn (exp_pos _).le
  have ha' : 0 ≤ a := by unfold a; positivity
  have hc : 0 < c := by unfold c; positivity
  have hb : 0 < b := by unfold b; positivity
  have hb' : log b ≤ log r/2+u := by
    unfold b
    apply log_pair_budget (by positivity) (by positivity)
    · rw [log_sqrt (by positivity),log_div hm.ne' hd.ne']; linarith
    rw [log_exp]; linarith
  have hc' : log c = u + (log r/2-10000*u) := by
    unfold c; rw [log_mul (by positivity) (by positivity),log_exp,log_exp]
  have hbc : log (b+c) ≤ log r/2+2*u := log_pair_budget hb hc (by linarith) (by linarith)
  refine le_trans (b := exp (log r-1000*u)+(c*(b+c)+b*c)) (by gcongr) ?_
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_exp]
  repeat' apply log_pair_budget (by positivity) (by positivity)
  all_goals simp (disch := positivity) only [log_mul,log_exp]
  all_goals linarith
end CausalEraseGatesRaiseLinearAttentionRecall
