/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.FailureBudget

/-!
# Failure bounds for the initial and later list estimates
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


variable {L s m r d Z B P g : ℝ}

theorem list_failure_budget (hL : 1 ≤ L) (hs : 10000*L ≤ s)
    (hm : 0 < m) (hm' : log m ≤ L)
    (hr : 0 < r) (hr' : log r ≤ L) (hd : 0 < d) (hd' : log d ≤ L)
    (hz : 0 < Z) (hz' : log Z ≤ -100*L) :
    let p₀ := exp (1-s) * exp (5/16)
    let p₁ := (exp (1-s) + m*Z) * exp (5/16)
    log (p₀ + (4 * (r + d) * exp (-s) + (m*p₁ + (m*p₀ + m*(m*p₁))))) ≤ -80*L := by
  intro p₀ p₁
  have h₀ : log p₀ ≤ -95*L := by
    unfold p₀
    rw [log_mul (by positivity) (by positivity),log_exp,log_exp]; linarith
  have h₁ : log p₁ ≤ -95*L := test_failure_budget hL hs hm hm' hz hz'
  have h₂ : log (r+d) ≤ 2*L :=
    log_pair_budget hr hd (by linarith) (by linarith)
  have h₃ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  have hp₀ : 0 < p₀ := by unfold p₀; positivity
  have hp₁ : 0 < p₁ := by unfold p₁; positivity
  repeat' apply log_pair_budget (by positivity) (by positivity)
  all_goals try simp (disch := positivity) only [log_mul,log_exp]
  all_goals linarith

theorem initial_failure_budget (hL : 1 ≤ L) (hb : 0 < B) (hb' : log B ≤ L)
    (hp : 0 < P) (hp' : log P ≤ -80*L) :
    B*(B*P) + B*P ≤ exp (-50*L) := by
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_exp]
  apply log_pair_budget (by positivity) (by positivity) <;>
    simp (disch := positivity) only [log_mul] <;> linarith

theorem list_count_failure {D : ℕ} (hL : 1 ≤ L) (hm : 0 < m) (hm' : log m ≤ L)
    (hg : 10*L ≤ D*(g-L)) :
    m*(m^D*(exp (-g)^D + exp (-g)^D)) ≤ exp (-7*L) := by
  rw [← two_mul]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  simp (disch := positivity) only [log_mul,log_pow,log_exp]
  have h := mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg D : (0:ℝ) ≤ D)
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem later_failure_budget {D : ℕ} (hL : 1 ≤ L) (hm : 0 < m) (hm' : log m ≤ L)
    (hg : 10*L ≤ D*(g-L)) (hp : 0 < P) (hp' : log P ≤ -80*L) :
    m*(m^D*(exp (-g)^D + exp (-g)^D)) + P ≤ exp (-5*L) := by
  have h := log_le_log (by positivity) (list_count_failure hL hm hm' hg)
  rw [log_exp] at h
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_exp]
  exact log_pair_budget (by positivity) hp (by linarith) (by linarith)
end CausalEraseGatesRaiseLinearAttentionRecall
