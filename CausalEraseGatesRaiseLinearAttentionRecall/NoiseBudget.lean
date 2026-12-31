/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.WriteLog
public import CausalEraseGatesRaiseLinearAttentionRecall.EraseLog

/-!
# Common numerical tests for the concentration estimates
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


variable {L u T x y p B s d : ℝ}

/-- Shared increment and variance tests, including the contribution of
the exceptional set. The log of y is the chosen concentration scale. -/
theorem noise_budget (hu : 1 ≤ u) (hL : 100*u ≤ L)
    (ht : 1 ≤ T) (ht' : log T ≤ L) (hx : 0 < x) (hy : 0 < y)
    (hp : 0 < p) (hb : 0 < B)
    (hi : log T + 2*log x ≤ 2*log y - 2000*u)
    (hy' : -L ≤ log y) (hp' : log p ≤ -100*L) (hb' : log B ≤ 4*L) :
    x ≤ y/4 ∧ T*x^2 + T*(p*B^2) ≤ (y/4)^2 := by
  have hT : 0 < T := by linarith
  have hh := log_nonneg ht
  have h₄ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  constructor
  · apply (log_le_log_iff hx (by positivity)).mp
    rw [log_div hy.ne' (by norm_num)]
    linarith
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,Nat.cast_ofNat,log_div hy.ne' (by norm_num)]
  apply log_pair_budget (by positivity) (by positivity) <;>
    simp (disch := positivity) only [log_mul,log_pow,Nat.cast_ofNat] <;> linarith

/-- Apply the same increment and variance test without a tail term. -/
theorem noise_budget_clean (hu : 1 ≤ u) (ht : 1 ≤ T) (hx : 0 < x) (hy : 0 < y)
    (hi : log T + 2*log x ≤ 2*log y - 2000*u) :
    x ≤ y/128 ∧ T*x^2 ≤ y^2/48 ∧ x ≤ y/4 ∧ T*x^2 ≤ (y/4)^2 := by
  have hT : 0 < T := by linarith
  have hh := log_nonneg ht
  have h₁ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 128)
  have h₂ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 48)
  have h₄ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  refine ⟨?_,?_,?_,?_⟩ <;>
    apply (log_le_log_iff (by positivity) (by positivity)).mp <;>
    simp (disch := positivity) only [log_mul,log_pow,Nat.cast_ofNat,log_div] <;> linarith

/-- Scale used for both key and value projections. -/
theorem projection_budget (hd : 0 < d) (hs : 0 < s) (hs' : log s ≤ u)
    (hL : 1 ≤ L) (h : 10000*L ≤ s) :
    let A := √(s/d)
    0 < A ∧ log A ≤ u-log d/2 ∧ s ≤ d*A^2 ∧
      log (2*exp (-d*A^2/2)) ≤ -4000*L := by
  intro A
  have ha : 0 < A := by unfold A; positivity
  have hh : d*A^2 = s := by
    unfold A
    rw [sq_sqrt (by positivity),mul_div_cancel₀ _ hd.ne']
  have h₁ := log_nonneg (show 1 ≤ s by linarith)
  refine ⟨ha,?_,hh.ge,?_⟩
  · unfold A
    rw [log_sqrt (by positivity),log_div hs.ne' hd.ne']
    linarith
  · rw [log_mul (by positivity) (by positivity),log_exp,neg_mul,hh]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem weight_tail_budget (hL : 1 ≤ L) (h : 10000*L ≤ s) :
    2*(√2*exp (-(s/√2))) ≤ exp (-2000*L) := by
  have hs : 0 < s := by linarith
  have hh : s/2 ≤ s/√2 := div_le_div_of_nonneg_left hs.le (by positivity)
    (by rw [Real.sqrt_le_iff]; norm_num)
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  simp (disch := positivity) only [log_mul,log_sqrt,log_exp]
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
end CausalEraseGatesRaiseLinearAttentionRecall
