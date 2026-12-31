/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.NoiseBudget

/-!
# Numerical tests for the carried write terms in erase batches
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


variable {T r d u L Z R : ℝ}

set_option maxHeartbeats 800000 in
theorem erase_noise_budget (hu : 1 ≤ u) (hd : 10000000*u ≤ log d) (hr : 10000000*u ≤ log r)
    (he : L = log r+log d) (ht : 1 ≤ T) (ht' : log T ≤ log r-5000000*u)
    (ha : 0 < R) (ha' : log R ≤ u-log d/2) (hz : 0 < Z) (hz' : log Z ≤ u-log r/2)
    (hv : log (2*exp (-r*Z^2/2)) ≤ -4000*L) :
    let t := exp (log r/2-20000*u)
    let c := exp (-20000*u)
    (1 ≤ t/4 ∧ T ≤ (t/4)^2) ∧
    (Z ≤ c/4 ∧ T*Z^2 + T*(2*exp (-r*Z^2/2)) ≤ (c/4)^2) ∧
    (R ≤ t/4 ∧ T*R^2 ≤ (t/4)^2) ∧
    (Z*R ≤ c/4 ∧ T*(Z*R)^2 + T*(2*exp (-r*Z^2/2)*R^2) ≤ (c/4)^2) := by
  have hL : 100*u ≤ L := by linarith
  have ht'' : log T ≤ L := by linarith
  have hi : log (2*exp (-r*Z^2/2)) ≤ -100*L := by linarith
  intro t c
  have hp : 0 < t := exp_pos _
  have hc : 0 < c := exp_pos _
  have h₁ : log t = log r/2-20000*u := log_exp _
  have h₂ : log c = -20000*u := log_exp _
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [one_pow,mul_one] using (noise_budget_clean hu ht one_pos hp
      (by rw [log_one]; linarith)).2.2
  · simpa only [one_pow,mul_one] using noise_budget hu hL ht ht'' hz hc
      (by positivity) one_pos (by linarith) (by linarith) hi (by rw [log_one]; linarith)
  · exact (noise_budget_clean hu ht ha hp (by linarith)).2.2
  · exact noise_budget hu hL ht ht'' (mul_pos hz ha) hc (by positivity) ha
      (by rw [log_mul hz.ne' ha.ne']; linarith) (by linarith) hi (by linarith)
end CausalEraseGatesRaiseLinearAttentionRecall
