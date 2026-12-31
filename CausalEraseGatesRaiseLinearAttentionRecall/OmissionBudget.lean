/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.NoiseBudget

/-!
# Energy and overlap tests for projected values
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


variable {u L d r s W A B : ℝ}

set_option maxHeartbeats 800000 in
/-- In the omission argument the lower Frobenius allowance loses a
factor of two to the omitted summand. -/
theorem omitted_energy_budget (hu : 1 ≤ u) (hd : 10000000*u ≤ log d) (hr : log d ≤ log r)
    (he : L = log r+log d) (hr₀ : 0 < r) (hs : 0 < s) (hs' : log s ≤ u)
    (hw : 0 < W) (hw' : log W ≤ log d/2-30000*u) :
    let a := exp (log d-20*u)
    let l := exp (L/2-2*u)
    let N := exp (L/2+u)
    let H := exp (log r/2+10*u)
    W ≤ l ∧ (√a + W)^2 ≤ (l-W)^2/r - s*((H+W)*(N+W))/r := by
  intro a l N H
  have ha : 0 < a := exp_pos _
  have hl : 0 < l := exp_pos _
  have hN : 0 < N := exp_pos _
  have hH : 0 < H := exp_pos _
  have ha' : log a = log d-20*u := log_exp _
  have hl' : log l = L/2-2*u := log_exp _
  have hN' : log N = L/2+u := log_exp _
  have hH' : log H = log r/2+10*u := log_exp _
  have h₂ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have hw₂ : W ≤ l/2 := by
    apply (log_le_log_iff hw (by positivity)).mp
    rw [log_div hl.ne' (by positivity)]; linarith
  have h₁ : log (√a + W) ≤ log d/2-9*u :=
    log_pair_budget (by positivity) hw (by rw [log_sqrt ha.le]; linarith) (by linarith)
  have h₃ : log (H+W) ≤ log r/2+11*u :=
    log_pair_budget hH hw (by linarith) (by linarith)
  have h₄ : log (N+W) ≤ L/2+2*u :=
    log_pair_budget hN hw (by linarith) (by linarith)
  refine ⟨by linarith, ?_⟩
  rw [le_sub_iff_add_le]
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by positivity : 0 ≤ l/2) (by linarith : l/2 ≤ l-W) 2) hr₀.le)
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_div (by positivity) hr₀.ne',log_pow,Nat.cast_ofNat,log_div hl.ne' (by positivity)]
  apply log_pair_budget (by positivity) (by positivity)
  · rw [log_pow,Nat.cast_ofNat]; linarith
  · simp (disch := positivity) only [log_div,log_mul]; linarith

set_option maxHeartbeats 600000 in
/-- The product WA handles either a random original key or a carried
key of norm at most one with constant weight. -/
theorem omitted_overlap_budget (hu : 1 ≤ u) (hd : 10000000*u ≤ log d) (hr : log d ≤ log r)
    (hw : 0 < W) (hw' : log W ≤ log d/2-30000*u)
    (ha : 0 < A) (ha' : log W + log A ≤ 4*u)
    (hb : 0 < B) (hb' : log B ≤ u-log r/2) :
    let H := exp (log r/2+10*u)
    let C := exp (log d/2+u)
    B*((H+W)*(C+W*B)) + W*(A*(C+W*B)) + W*B*C ≤ exp (log d/2+30*u) := by
  intro H C
  have hc : 0 < C := exp_pos _
  have hh : 0 < H := exp_pos _
  have hc' : log C = log d/2+u := log_exp _
  have hh' : log H = log r/2+10*u := log_exp _
  have h₁ : log (H+W) ≤ log r/2+11*u :=
    log_pair_budget hh hw (by linarith) (by linarith)
  have h₂ : log (C+W*B) ≤ log d/2+2*u :=
    log_pair_budget hc (by positivity) (by linarith) (by rw [log_mul hw.ne' hb.ne']; linarith)
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_exp]
  repeat' apply log_pair_budget (by positivity) (by positivity)
  all_goals simp (disch := positivity) only [log_mul]; linarith
end CausalEraseGatesRaiseLinearAttentionRecall
