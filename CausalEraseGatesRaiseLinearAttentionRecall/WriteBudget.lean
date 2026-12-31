/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.NoiseBudget

/-!
# Simultaneous numerical hypotheses for the write update
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


variable {L u T d r s R B A Z p Γ : ℝ}

theorem weight_absolute_budget (hu : 1 ≤ u) (hL : 100*u ≤ L)
    (hd : 0 < d) (hr : 0 < r) (h : L = log r+log d) (ht : 1 ≤ T)
    (hs : 0 < s) (hs' : log s ≤ u) (hΓ : 0 < Γ) (hΓ' : log Γ ≤ L/2) :
    |4+s*(√(r*d)*Γ/T)| + |r*d/T| * Γ ≤ exp (3*L) := by
  have hp : 0 < T := by linarith
  have ht' := log_nonneg ht
  rw [abs_of_pos (by positivity),abs_of_pos (by positivity)]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_exp]
  apply log_pair_budget (by positivity) (by positivity)
  · apply log_pair_budget (by positivity) (by positivity)
    · linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
    · simp (disch := positivity) only [log_mul,log_sqrt,log_div]
      linarith
  · simp (disch := positivity) only [log_mul,log_div]
    linarith

theorem write_operator_budget (hu : 1 ≤ u) (ht : 0 < T) (hd : 0 < d) (hr : 0 < r)
    (he : L = log r+log d) (hR : 0 < R) (hR' : log R ≤ log d/2-30000*u)
    (hT : log T+2*log R ≤ L-60000*u) :
    let b := exp (max (log d) (log r)/2-20000*u)
    R ≤ b/128 ∧ T*(R^2/r) ≤ b^2/48 ∧ T*(R^2/d) ≤ b^2/48 := by
  intro b
  have hd' := le_max_left (log d) (log r)
  have hr' := le_max_right (log d) (log r)
  have h₁ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 128)
  have h₂ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 48)
  unfold b
  refine ⟨?_,?_,?_⟩ <;>
    apply (log_le_log_iff (by positivity) (by positivity)).mp <;>
    simp (disch := positivity) only [log_mul,log_pow,Nat.cast_ofNat,log_div,log_exp] <;> linarith

set_option maxHeartbeats 800000 in
/-- The four tests in Section 3.6 other than the operator test.
The two middle scales use opposite dimensions. -/
theorem write_noise_budget (hu : 1 ≤ u) (hd : 10000000*u ≤ log d) (hr : 10000000*u ≤ log r)
    (he : L = log r+log d) (ht : 1 ≤ T) (ht' : log T ≤ L)
    (hR : 0 < R) (hT : log T+2*log R ≤ L-60000*u)
    (ha : 0 < A) (ha' : log A ≤ u-log d/2) (hz : 0 < Z) (hz' : log Z ≤ u-log r/2)
    (hk : log (2*exp (-d*A^2/2)) ≤ -4000*L) (hv : log (2*exp (-r*Z^2/2)) ≤ -4000*L)
    (hp : p = exp (-2000*L)) (hb : B = exp (3*L)) :
    let a := exp (L/2-20000*u)
    let e := exp (log r/2-20000*u)
    let f := exp (log d/2-20000*u)
    let g := exp (-20000*u)
    R ≤ a/4 ∧ T*R^2 + T*(p*B^2) ≤ (a/4)^2 ∧
    (R*A ≤ e/4 ∧ T*(R*A)^2 + T*((p+2*exp (-d*A^2/2))*B^2) ≤ (e/4)^2) ∧
    (R*Z ≤ f/4 ∧ T*(R*Z)^2 + T*((p+2*exp (-r*Z^2/2))*B^2) ≤ (f/4)^2) ∧
    (R*A*Z ≤ g/4 ∧ T*(R*A*Z)^2 +
      T*((p+(2*exp (-d*A^2/2)+2*exp (-r*Z^2/2)))*B^2) ≤ (g/4)^2) := by
  have hL : 100*u ≤ L := by linarith
  subst p B
  have h₁ : log (exp (-2000*L)) ≤ -100*L-1 := by rw [log_exp]; linarith
  have h₂ : log (exp (3*L)) ≤ 4*L := by rw [log_exp]; linarith
  have h₃ := noise_budget hu hL ht ht' hR (exp_pos (L/2-20000*u))
    (exp_pos (-2000*L)) (exp_pos (3*L)) (by rw [log_exp]; linarith)
    (by rw [log_exp]; linarith) (by linarith) h₂
  refine ⟨h₃.1,h₃.2,?_,?_,?_⟩
  · refine noise_budget hu hL ht ht' (by positivity) (by positivity)
      (by positivity) (by positivity) ?_ ?_ ?_ h₂
    · rw [log_mul hR.ne' ha.ne',log_exp]; linarith
    · rw [log_exp]; linarith
    · exact log_pair_budget (by positivity) (by positivity) h₁ (by linarith)
  · refine noise_budget hu hL ht ht' (by positivity) (by positivity)
      (by positivity) (by positivity) ?_ ?_ ?_ h₂
    · rw [log_mul hR.ne' hz.ne',log_exp]; linarith
    · rw [log_exp]; linarith
    · exact log_pair_budget (by positivity) (by positivity) h₁ (by linarith)
  · refine noise_budget hu hL ht ht' (by positivity) (by positivity)
      (by positivity) (by positivity) ?_ ?_ ?_ h₂
    · rw [log_mul (by positivity) hz.ne',log_mul hR.ne' ha.ne',log_exp]; linarith
    · rw [log_exp]; linarith
    · exact log_pair_budget (by positivity) (by positivity) h₁
        (log_pair_budget (by positivity) (by positivity) (by linarith) (by linarith))
end CausalEraseGatesRaiseLinearAttentionRecall
