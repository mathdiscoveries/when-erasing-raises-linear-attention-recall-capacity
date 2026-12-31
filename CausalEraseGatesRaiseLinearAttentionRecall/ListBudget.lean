/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.NoiseBudget

/-!
# Common concentration parameters for the two correction lists
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


variable {L u N D R A d r q m H : ℝ}

/-- The variance term has a list-count part and an exceptional-value
part. Only the latter is multiplied by the full sample length. -/
theorem list_variance_budget {x y p : ℝ}
    (hu : 1 ≤ u) (hL : 10000000*u ≤ L) (hm : 0 < m) (hm' : log m ≤ L)
    (hn : 0 < N) (hx : 0 < x) (hy : 0 < y) (hr : 0 < R) (hp : 0 < p)
    (hx' : log x ≤ 10*u) (hy' : -L ≤ log y) (hp' : log p ≤ -4000*L)
    (hi : log (1+N) + 2*log (R*x) ≤ 2*log y-2000*u) :
    R*x ≤ y/4 ∧ N*(R*x)^2 + m*(p*x^2) ≤ (y/4)^2 := by
  have h := log_nonneg (show 1 ≤ 1+N by linarith)
  have h' := log_le_log hn (show N ≤ 1+N by linarith)
  have h₄ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  constructor
  · apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_div hy.ne' (by norm_num)]
    linarith
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,Nat.cast_ofNat,log_div hy.ne' (by norm_num)]
  apply log_pair_budget (by positivity) (by positivity)
  · rw [log_mul hn.ne' (by positivity),log_pow,Nat.cast_ofNat]
    linarith
  · simp (disch := positivity) only [log_mul,log_pow,Nat.cast_ofNat]
    linarith

theorem list_norm_budget (hu : 1 ≤ u) (hn : 0 < N) (hD : 0 < D) (hD' : log D ≤ u)
    (ha : 0 < A) (ha' : log A ≤ u-log d/2)
    (hN : log (1+N) ≤ log r+log d-990000*u) :
    let a := exp (log (1+N)/2+2000*u)
    let e := exp (log r/2-300000*u)
    (D ≤ a/4 ∧ N*D^2 ≤ (a/4)^2) ∧ (D*A ≤ e/4 ∧ N*(D*A)^2 ≤ (e/4)^2) := by
  intro a e
  have ht : 1 ≤ 1+N := by linarith
  have h₁ := (noise_budget_clean hu ht hD (exp_pos (log (1+N)/2+2000*u))
    (by rw [log_exp]; linarith)).2.2
  have h₂ := (noise_budget_clean hu ht (mul_pos hD ha) (exp_pos (log r/2-300000*u))
    (by rw [log_mul hD.ne' ha.ne',log_exp]; linarith)).2.2
  have hh : N ≤ 1+N := by linarith
  exact ⟨⟨h₁.1,(mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans h₁.2⟩,
    h₂.1,(mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans h₂.2⟩

set_option maxHeartbeats 500000 in
theorem list_score_budget (hu : 1 ≤ u) (hd : 10000000*u ≤ log d) (hr : 10000000*u ≤ log r)
    (he : L = log r+log d) (hm : 0 < m) (hm' : log m ≤ L)
    (hn : 0 < N) (hN : log (1+N) ≤ L-990000*u)
    (hD : 0 < D) (hD' : log D ≤ u)
    (ha : 0 < A) (ha' : log A ≤ u-log d/2) (hz : 0 < R) (hz' : log R ≤ u-log r/2)
    (hv : log (2*exp (-r*R^2/2)) ≤ -4000*L) :
    let b := exp (log d/2-300000*u)
    let f := exp (-300000*u)
    let p := 2*exp (-r*R^2/2)
    (R*D ≤ b/4 ∧ N*(R*D)^2 + m*(p*D^2) ≤ (b/4)^2) ∧
    (R*(D*A) ≤ f/4 ∧ N*(R*(D*A))^2 + m*(p*(D*A)^2) ≤ (f/4)^2) := by
  have hL : 10000000*u ≤ L := by linarith
  constructor
  · refine list_variance_budget hu hL hm hm' hn hD (exp_pos _) hz (by positivity)
      (by linarith) (by rw [log_exp]; linarith) hv ?_
    rw [log_mul hz.ne' hD.ne',log_exp]; linarith
  · refine list_variance_budget hu hL hm hm' hn (mul_pos hD ha) (exp_pos _) hz (by positivity)
      (by rw [log_mul hD.ne' ha.ne']; linarith) (by rw [log_exp]; linarith) hv ?_
    rw [log_mul hz.ne' (by positivity),log_mul hD.ne' ha.ne',log_exp]; linarith
end CausalEraseGatesRaiseLinearAttentionRecall
