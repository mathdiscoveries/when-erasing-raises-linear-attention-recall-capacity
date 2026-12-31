/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.ListBudget

/-!
# Operator and count parameters in the correction estimates
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


variable {L u N D d r q m H Q μ P c δ : ℝ}

theorem list_operator_budget (hu : 1 ≤ u) (hd : 10000000*u ≤ log d)
    (hD : 0 < D) (hD' : log D ≤ u)
    (hq : 0 < q) (hq' : log q ≤ -990000*u) (hH : 0 < H) (hH' : log H ≤ log r+10*u) :
    let b := exp (log d/2-300000*u)
    let a := exp (max (log d) (log r)/2-299000*u)
    D ≤ a/128 ∧ (b/4)^2 ≤ a^2/48 ∧ D*(q*H) ≤ a^2/48 := by
  have hh := le_max_left (log d) (log r)
  have hh' := le_max_right (log d) (log r)
  have h₁ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 128)
  have h₂ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 48)
  have h₄ := log_nonneg (by norm_num : (1:ℝ) ≤ 4)
  refine ⟨?_,?_,?_⟩ <;>
    apply (log_le_log_iff (by positivity) (by positivity)).mp <;>
    simp (disch := positivity) only [log_mul,log_pow,Nat.cast_ofNat,log_div,log_exp] <;>
    linarith

/-- First correction. Both the rival and own-list probabilities can
be charged to Q raised to the power negative c. -/
theorem first_list_budget (hQ : 1 < Q) (hμ : 1 < μ)
    (hc : c ≤ δ/200) (hu : u = c*log Q/1000000) (hu' : 1 ≤ u)
    (hL : 10000000*u ≤ log Q) (hm : m ≤ Q) :
    let q := Q^(-c)
    let N := Q*q
    m*exp (-((1+δ/2)*(log Q+log μ))) ≤ q ∧ exp (-(c*log Q)) ≤ q ∧
    m*q ≤ N ∧ log q ≤ -990000*u ∧ log (1+N) ≤ log Q-990000*u := by
  intro q N
  have hp : 0 < Q := by linarith
  have hq : 0 < q := by unfold q; positivity
  have hn : 0 < N := mul_pos hp hq
  have he : log q = -(c*log Q) := by unfold q; rw [log_rpow hp]; ring
  have h : 0 < c*log Q := by linarith
  have hδ : 0 < δ := by
    by_contra! hd
    exact h.not_ge (mul_nonpos_of_nonpos_of_nonneg (by linarith) (log_pos hQ).le)
  refine ⟨(mul_le_mul_of_nonneg_right hm (exp_pos _).le).trans ?_,?_,
    mul_le_mul_of_nonneg_right hm hq.le,by linarith,?_⟩
  · apply (log_le_log_iff (by positivity) hq).mp
    rw [log_mul hp.ne' (by positivity),log_exp]
    linarith [mul_le_mul_of_nonneg_right hc (log_pos hQ).le,log_pos hμ,mul_pos hδ (log_pos hμ)]
  · rw [← he,exp_log hq]
  · refine log_pair_budget one_pos hn (by rw [log_one]; linarith) ?_
    unfold N
    rw [log_mul hp.ne' hq.ne']
    linarith

/-- Later correction. Use N/Q as the per-key probability allowance.
This works also if the length of the previous batch exceeds the main size. -/
theorem next_list_budget (hQ : 1 < Q) (hμ : 1 < μ) (hδ : 0 < δ)
    (hp : 0 < P) (hm : m ≤ Q) (hP : P ≤ Q)
    (hu : 1 ≤ u) (hL : 10000000*u ≤ log Q) (hδ' : 200000000*u ≤ δ*log Q) :
    let N := P*Q^(-δ/2)/μ
    let q := N/Q
    P*exp (-((1+δ/2)*(log Q+log μ))) ≤ q ∧
      m*q ≤ N ∧ log q ≤ -990000*u ∧ log (1+N) ≤ log Q-990000*u := by
  intro N q
  have h : 0 < Q := by linarith
  have h' : 0 < μ := by linarith
  have hn : 0 < N := by unfold N; positivity
  have hq : 0 < q := by unfold q; positivity
  have he : log N = log P+(-δ/2)*log Q-log μ := by
    unfold N
    rw [log_div (by positivity) h'.ne',log_mul hp.ne' (by positivity),log_rpow h]
  have hf : log q = log N-log Q := log_div hn.ne' h.ne'
  have hh := log_le_log hp hP
  have hμ' := log_pos hμ
  refine ⟨?_,(mul_le_mul_of_nonneg_right hm hq.le).trans_eq (mul_div_cancel₀ _ h.ne'),
    by linarith,log_pair_budget one_pos hn (by rw [log_one]; linarith) (by linarith)⟩
  apply (log_le_log_iff (by positivity) hq).mp
  rw [log_mul hp.ne' (by positivity),log_exp]
  linarith [mul_pos hδ hμ']
end CausalEraseGatesRaiseLinearAttentionRecall
