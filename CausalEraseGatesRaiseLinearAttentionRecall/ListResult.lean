/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.ListOperatorBudget

/-!
# Bounds after assembling the repair matrices
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


variable {L u D d r T N q s A R Γ : ℝ}

theorem initial_list_factor {B Q c : ℝ} (hu : 1 ≤ u) (hQ : 0 < Q)
    (hu' : u = c*log Q/1000000) (hb : 1 ≤ B) (hb' : B ≤ 2*Q^(c/16)) :
    log B ≤ 62501*u ∧ log (2*(B^2+B)) ≤ 125010*u := by
  have h₀ : 0 < B := by linarith
  have h₁ := log_le_log h₀ hb'
  rw [log_mul (by positivity) (by positivity),log_rpow hQ] at h₁
  have h₂ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  refine ⟨by linarith,?_⟩
  rw [log_mul (by positivity) (by positivity)]
  have h₃ : log (B^2+B) ≤ 125009*u := by
    apply log_pair_budget (by positivity) (by positivity)
    · rw [log_pow,Nat.cast_ofNat]; linarith
    · linarith
  linarith

/-- The two Frobenius cutoffs allow different costs for assembling the blocks. -/
theorem list_cutoff_test (hs : 0 < s) (hs' : log s ≤ u)
    (hT : 0 < T) (hΓ : 0 < Γ)
    (h : log T + log (1+N)/2 + 2001*u ≤ log Γ) :
    T*(exp (log (1+N)/2+2000*u)*s) ≤ Γ := by
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  simp (disch := positivity) only [log_mul,log_exp]
  linarith

set_option maxHeartbeats 800000 in
theorem list_result_budget (hu : 1 ≤ u) (hd : 10000000*u ≤ log d) (hr : 10000000*u ≤ log r)
    (hs : 0 < s) (hs' : log s ≤ u) (ht : 0 < T) (ht' : log T ≤ 125010*u)
    (hq : 0 < q) (hq' : log q ≤ -990000*u) (hD : 0 < D) (hD' : log D ≤ u)
    (ha : 0 < A) (ha' : log A ≤ u-log d/2) (hz : 0 < R) (hz' : log R ≤ u-log r/2) :
    let b := exp (log d/2-300000*u)
    let c := exp (max (log d) (log r)/2-299000*u)
    let e := exp (log r/2-300000*u)
    let f := exp (-300000*u)
    T*(c*s) ≤ exp (max (log d) (log r)/2-100000*u) ∧
      T*(b*s+2*D) ≤ exp (log d/2-100000*u) ∧
      T*(e*s+q+D) ≤ exp (log r/2-100000*u) ∧
      T*(f*s+2*(D*A)+q+D*R) ≤ exp (-100000*u) := by
  dsimp only
  have h₂ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  refine ⟨?_,?_,?_,?_⟩ <;>
    apply (log_le_log_iff (by positivity) (by positivity)).mp <;>
    rw [log_mul ht.ne' (by positivity),log_exp,add_comm,← le_sub_iff_add_le]
  all_goals repeat' apply log_pair_budget (by positivity) (by positivity)
  all_goals try simp (disch := positivity) only [log_mul,log_exp]
  all_goals linarith
end CausalEraseGatesRaiseLinearAttentionRecall
