/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.WriteBudget

/-!
# Write increment allowances in the induction
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


variable {L u T s d r A R : ℝ}

set_option maxHeartbeats 800000 in
/-- Per-batch allowances for the five parts (Frobenius, operator, column, row
and score) used in a write step of the Section 3.5 induction. Image and score
allowances include room for fresh observations. -/
theorem write_result_budget (hu : 1 ≤ u) (hd : 10000000*u ≤ log d) (hr : 10000000*u ≤ log r)
    (he : L = log r+log d)
    (hs : 0 < s) (hs' : log s ≤ u) (ht : 0 < T) (ht' : log T ≤ L)
    (ht₀ : 5000000*u ≤ log T)
    (ha : 0 < A) (ha' : log A ≤ u-log d/2)
    (hR : 0 < R) (hR' : log R ≤ log d/2-30000*u) :
    let a := exp (L/2-20000*u)
    let b := exp (max (log d) (log r)/2-20000*u)
    let e := exp (log r/2-20000*u)
    let f := exp (log d/2-20000*u)
    let g := exp (-20000*u)
    a*s + exp (L/2-250000*u) ≤ exp (L/2-10000*u) ∧
    b*s + T*(exp (-2000*L)*exp (3*L)) + exp (max (log d) (log r)/2-100000*u)
      ≤ exp (max (log d) (log r)/2-10000*u) ∧
    e*s + exp (log r/2-15000*u) ≤ exp (log r/2-10000*u) ∧
    f*s + exp (log d/2-100000*u) + R ≤ exp (log d/2-10000*u) ∧
    g*s + R*A + exp (-15000*u) + 2/T*2 ≤ exp (-10000*u) := by
  dsimp only
  have h₂ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have h₃ := le_max_left (log d) (log r)
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    apply (log_le_log_iff (by positivity) (by positivity)).mp <;> rw [log_exp]
  all_goals repeat' apply log_pair_budget (by positivity) (by positivity)
  all_goals try simp (disch := positivity) only [log_mul,log_div,log_exp]
  all_goals linarith
end CausalEraseGatesRaiseLinearAttentionRecall
