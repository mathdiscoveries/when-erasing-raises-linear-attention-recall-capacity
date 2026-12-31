/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.NoiseBudget

/-!
# Cutoff and signal allowances for the erase design
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


variable {u d r A D N n η : ℝ}

set_option maxHeartbeats 1200000 in
/-- After the flag count test, these bounds control the cutoff, image
and score costs of (3.11). The positive parameter n may overestimate
the actual count, including when the list is empty. -/
theorem flag_budget (hu : 1 ≤ u) (hd : 10000000*u ≤ log d)
    (ha : 0 < A) (ha' : log A ≤ u-log d/2)
    (hD : 0 < D) (hD' : log D ≤ u)
    (hn : 0 < n) (hn' : log n ≤ log (1+N)+1000*u)
    (hN : log (1+N) ≤ log d-29000000*u)
    (hη : 0 < η) (hη' : log η = (10000*u+log (1+N)-log d)/2) :
    let a := exp (log d-20*u)
    let Z := exp (log d/2+30*u)
    let W := exp (log d/2+u)
    let R := exp (5*u)
    let H := exp (log r/2+10*u)
    let c := 2/a
    2*√(n*(D*(c*2) + c*(c*Z)*(D + n*A))) ≤ η ∧
    (D + n*A)*(H*(2/√a)) + (D*(c*W) + n*(c*R))*H ≤ exp (log r/2-100000*u) ∧
    D*(2*A) + c*Z*(D + n*A) + R*(D*(c*W) + n*(c*R)) ≤ exp (-100000*u) := by
  intro a Z W R H c
  have h₁ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have ha₀ : 0 < a := exp_pos _
  have hz : 0 < Z := exp_pos _
  have hw : 0 < W := exp_pos _
  have hr : 0 < R := exp_pos _
  have hh : 0 < H := exp_pos _
  have hc : 0 < c := by unfold c; positivity
  have ha₁ : log a = log d-20*u := log_exp _
  have hz' : log Z = log d/2+30*u := log_exp _
  have hw' : log W = log d/2+u := log_exp _
  have hr' : log R = 5*u := log_exp _
  have hh' : log H = log r/2+10*u := log_exp _
  have hc' : log c ≤ 21*u-log d := by
    unfold c
    rw [log_div (by positivity) ha₀.ne']; linarith
  have h₂ : log (D + n*A) ≤ log d/2-2000000*u :=
    log_pair_budget hD (by positivity) (by linarith) (by rw [log_mul hn.ne' ha.ne']; linarith)
  have h₃ : log (D*(c*W) + n*(c*R)) ≤ -2000000*u := by
    apply log_pair_budget (by positivity) (by positivity) <;>
      simp (disch := positivity) only [log_mul] <;> linarith
  have h₄ : log (D*(c*2) + c*(c*Z)*(D + n*A)) ≤ 30*u-log d := by
    apply log_pair_budget (by positivity) (by positivity) <;>
      simp (disch := positivity) only [log_mul] <;> linarith
  refine ⟨?_,?_,?_⟩
  · apply (log_le_log_iff (by positivity) hη).mp
    rw [log_mul (by positivity) (by positivity),log_sqrt (by positivity),
      log_mul hn.ne' (by positivity)]
    linarith
  all_goals apply (log_le_log_iff (by positivity) (by positivity)).mp
  all_goals rw [log_exp]
  all_goals repeat' apply log_pair_budget (by positivity) (by positivity)
  all_goals simp (disch := positivity) only [log_mul,log_div,log_sqrt]; linarith
end CausalEraseGatesRaiseLinearAttentionRecall
