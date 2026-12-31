/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.LogBudget

/-!
# Batch lengths and list budgets in logarithmic units
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


variable {Q m μ u c δ T P : ℝ}

theorem log_batch_size (hQ : 0 < Q) (hm : 0 < m) (hμ : 0 < μ)
    (hu : u = c*log Q/1000000) (hδ : 200000000*u ≤ δ*log Q)
    (hu' : 1 ≤ u) (hm' : log Q-u ≤ log m) (hm'' : log m ≤ log Q)
    (ht : μ*Q^(δ/6) ≤ T) (ht' : T ≤ m*Q^(-c/16)) :
    0 < T ∧ log μ+30000000*u ≤ log T ∧ log T ≤ log m-62500*u ∧
      log T ≤ log Q-62500*u ∧
      (m*Q^(-c/8) ≤ T → log Q-125001*u ≤ log T) := by
  have hp : 0 < T := lt_of_lt_of_le (by positivity) ht
  have hl := log_le_log (by positivity) ht
  have hh := log_le_log hp ht'
  rw [log_mul hμ.ne' (by positivity),log_rpow hQ] at hl
  rw [log_mul hm.ne' (by positivity),log_rpow hQ] at hh
  refine ⟨hp,by linarith,by linarith,by linarith,fun h => ?_⟩
  have h' := log_le_log (by positivity) h
  rw [log_mul hm.ne' (by positivity),log_rpow hQ] at h'
  linarith

/-- Previous batch length P enters the bound for the expected total
number of flags. Adding one allows a uniform budget for short batches. -/
theorem log_flag_budget (hQ : 0 < Q) (hμ : 0 < μ) (ht : 0 < T)
    (hp : 0 < P) (hu : 1 ≤ u) (hδ : 200000000*u ≤ δ*log Q)
    (hl : log μ+30000000*u ≤ log T)
    (hp' : P ≤ 2*Q^(δ/24)*T) :
    let N := P*Q^(-δ/2)/μ
    0 < N ∧ log N ≤ log T-log μ-90000000*u ∧
      log (1+N) ≤ log T-log μ-29000000*u := by
  intro N
  have hn : 0 < N := by unfold N; positivity
  have hh : log N ≤ log T-log μ-90000000*u := by
    have hb := log_le_log hp hp'
    rw [log_mul (by positivity) ht.ne',log_mul (by positivity) (by positivity),
      log_rpow hQ] at hb
    unfold N
    rw [log_div (by positivity) hμ.ne',log_mul hp.ne' (by positivity),log_rpow hQ]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  refine ⟨hn,hh,log_pair_budget one_pos hn ?_ ?_⟩
  · rw [log_one]; linarith
  · linarith

/-- Tail probability of the last uncorrected batch after accounting
for both index choices and rounding of the length. -/
theorem last_batch_budget (hQ : 1 < Q) (hμ : 1 < μ) (hm : m ≤ Q)
    (hδ : 0 < δ) (ht : T = (⌈μ*Q^(δ/6)⌉₊ : ℝ)) :
    T*(m*exp (-((1+δ/2)*(log Q+log μ)))) ≤ 2*Q^(-δ/3) := by
  have hq : 0 < Q := by linarith
  have hμ' : 0 < μ := by linarith
  have hT : T ≤ 2*(μ*Q^(δ/6)) := by
    have h := one_le_mul_of_one_le_of_one_le hμ.le
      (one_le_rpow hQ.le (by positivity : 0 ≤ δ/6))
    rw [ht]
    linarith [Nat.ceil_lt_add_one (show 0 ≤ μ*Q^(δ/6) by positivity)]
  have ht' : 0 ≤ T := by rw [ht]; positivity
  have hp := mul_le_mul_of_nonneg_right hm
    (exp_pos (-((1+δ/2)*(log Q+log μ)))).le
  refine (mul_le_mul_of_nonneg_left hp ht').trans
    ((mul_le_mul_of_nonneg_right hT (by positivity)).trans ?_)
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  simp (disch := positivity) only [log_mul,log_rpow,log_exp]
  linarith [mul_pos hδ (log_pos hμ)]
end CausalEraseGatesRaiseLinearAttentionRecall
