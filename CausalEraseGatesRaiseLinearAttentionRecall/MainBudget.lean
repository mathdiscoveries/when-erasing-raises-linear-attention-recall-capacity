/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.NoiseBudget

/-!
# Frobenius and operator allowances in the main phase
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


variable {m L d r s u : ℝ}

theorem main_frobenius_budget (hu : 1 ≤ u) (hL : 10000000*u ≤ L)
    (hm : 0 < m) (hm' : log m ≤ L) (hm₀ : L-u ≤ log m)
    (hs : 0 < s) (hs' : log s ≤ u) (hs₀ : 10000*L ≤ s) :
    let a := exp (L/2+10*u)
    m*8 ≤ (a/4)^2 ∧ a*s ≤ m ∧ 10000*L ≤ a ∧ log (m+a*s) ≤ L+u := by
  intro a
  have ha : 0 < a := exp_pos _
  have ha' : log a = L/2+10*u := log_exp _
  have h₁ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  have h₂ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8)
  have h₃ := log_mul ha.ne' hs.ne'
  refine ⟨?_,(log_le_log_iff (by positivity) hm).mp (by linarith),
    hs₀.trans ((log_le_log_iff hs ha).mp (by linarith)),
    log_pair_budget hm (by positivity) (by linarith) (by linarith)⟩
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  simp (disch := positivity) only [log_mul, log_pow, log_div, Nat.cast_ofNat]
  linarith

theorem main_ratio_budget {M : ℝ} (hu : 1 ≤ u) (hM : 10000000*u ≤ M)
    (hm : 0 < m) (hd : 0 < d) (hm' : log m ≤ M + log d) :
    let U := exp (M/2+5*u)
    128 ≤ U ∧ m/d ≤ U^2/48 := by
  have h₂ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have h₁ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 128)
  have h₃ : log 48 ≤ 6 := by
    have h := log_le_log (by norm_num : (0:ℝ) < 48) (by norm_num : (48:ℝ) ≤ 2^6)
    rw [log_pow] at h
    norm_num at h
    linarith
  dsimp only
  constructor <;> apply (log_le_log_iff (by positivity) (by positivity)).mp
  all_goals simp (disch := positivity) only [log_div, log_pow, log_exp, Nat.cast_ofNat]; linarith

set_option maxHeartbeats 600000 in
theorem main_operator_budget (hu : 1 ≤ u)
    (hr : 10000000*u ≤ log r) (hd : 10000000*u ≤ log d) (he : L = log r+log d)
    (hm : 0 < m) (hm' : log m ≤ L) (hm₀ : L-u ≤ log m)
    (hr₀ : 0 < r) (hd₀ : 0 < d) (hs : 0 < s) (hs' : log s ≤ u) (hs₀ : 10000*L ≤ s) :
    let a := exp (L/2+10*u)
    let U := exp (max (log d) (log r)/2+5*u)
    let V := exp (log r/2+5*u)
    128 ≤ U ∧ m/r ≤ U^2/48 ∧ m/d ≤ U^2/48 ∧
    128 ≤ V ∧ m/d ≤ V^2/48 ∧
    U*s ≤ exp (max (log d) (log r)/2+10*u) ∧ V*s + m/d ≤ exp (log r+10*u) ∧
    m+a*s+s*(U*s*√(m+a*s)) ≤ m+exp (L-2000000*u) := by
  intro a U V
  have h₁ := le_max_left (log d) (log r)
  have h₂ := le_max_right (log d) (log r)
  have h₃ : max (log d) (log r) ≤ L-10000000*u := max_le (by linarith) (by linarith)
  have hu' := hd.trans h₁
  have h₄ := main_ratio_budget hu hu' hm hr₀ (by linarith)
  have h₅ := main_ratio_budget hu hu' hm hd₀ (by linarith)
  have h₆ := main_ratio_budget hu hr hm hd₀ (by linarith)
  have h₇ := (main_frobenius_budget hu (by linarith) hm hm' hm₀ hs hs' hs₀).2.2.2
  refine ⟨h₄.1,h₄.2,h₅.2,h₆.1,h₆.2,?_,?_,?_⟩
  · unfold U
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) hs.ne',log_exp,log_exp]; linarith
  · unfold V
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_exp]
    apply log_pair_budget (by positivity) (by positivity)
    · rw [log_mul (by positivity) hs.ne',log_exp]; linarith
    · rw [log_div hm.ne' hd₀.ne']; linarith
  rw [add_assoc]
  apply add_le_add_right
  unfold a U
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_exp]
  apply log_pair_budget (by positivity) (by positivity)
  all_goals simp (disch := positivity) only [log_mul, log_sqrt, log_exp]; linarith
end CausalEraseGatesRaiseLinearAttentionRecall
