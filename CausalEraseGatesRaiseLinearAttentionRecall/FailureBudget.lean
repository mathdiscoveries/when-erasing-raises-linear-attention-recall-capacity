/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.NoiseBudget

/-!
# Summing the simultaneous test errors for write and erase batches
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


variable {L s T r d m p U Z : ℝ}

/-- Both kinds of batch need a union over up to m² score tests. -/
theorem test_failure_budget (hL : 1 ≤ L) (hs : 10000*L ≤ s)
    (ht : 0 < T) (ht' : log T ≤ L) (hp : 0 < p) (hp' : log p ≤ -100*L) :
    log ((exp (1-s) + T*p) * exp (5/16)) ≤ -95*L := by
  rw [log_mul (by positivity) (by positivity),log_exp]
  have hh : log (exp (1-s) + T*p) ≤ -97*L := by
    apply log_pair_budget (by positivity) (by positivity)
    · rw [log_exp]; linarith
    · rw [log_mul ht.ne' hp.ne']; linarith
  linarith

set_option maxHeartbeats 800000 in
theorem write_failure_budget (hL : 1 ≤ L) (hs : 10000*L ≤ s)
    (ht : 0 < T) (ht' : log T ≤ L) (hm : 0 < m) (hm' : log m ≤ L)
    (hr : 0 < r) (hr' : log r ≤ L) (hd : 0 < d) (hd' : log d ≤ L)
    (hp : 0 < p) (hp' : log p ≤ -1000*L)
    (hu : 0 < U) (hu' : log U ≤ -1000*L) (hz : 0 < Z) (hz' : log Z ≤ -1000*L) :
    let P := fun q : ℝ => (exp (1-s) + T*q) * exp (5/16)
    T*p + ((P p + (4 * (r + d) * exp (-s) + T*p)) +
      (m*P (p+U) + (m*P (p+Z) + m*(m*P (p+(U+Z)))))) ≤ exp (-50*L) := by
  intro P
  have h₀ : log (r+d) ≤ 2*L :=
    log_pair_budget hr hd (by linarith) (by linarith)
  have h₁ : log (P p) ≤ -95*L := test_failure_budget hL hs ht ht' hp (by linarith)
  have h₂ : log (P (p+U)) ≤ -95*L := test_failure_budget hL hs ht ht' (by positivity)
    (log_pair_budget hp hu (by linarith) (by linarith))
  have h₃ : log (P (p+Z)) ≤ -95*L := test_failure_budget hL hs ht ht' (by positivity)
    (log_pair_budget hp hz (by linarith) (by linarith))
  have h₄ : log (P (p+(U+Z))) ≤ -95*L := test_failure_budget hL hs ht ht' (by positivity)
    (log_pair_budget hp (by positivity) (by linarith)
      (log_pair_budget hu hz (by linarith) (by linarith)))
  have h₅ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  have hP (q : ℝ) (hq : 0 < q) : 0 < P q := by unfold P; positivity
  have hp₁ := hP p hp
  have hp₂ := hP (p+U) (by positivity)
  have hp₃ := hP (p+Z) (by positivity)
  have hp₄ := hP (p+(U+Z)) (by positivity)
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_exp]
  repeat' apply log_pair_budget (by positivity) (by positivity)
  all_goals try simp (disch := positivity) only [log_mul,log_exp]
  all_goals linarith

set_option maxHeartbeats 1200000 in
theorem erase_failure_budget (hL : 1 ≤ L) (hs : 10000*L ≤ s)
    (ht : 0 < T) (ht' : log T ≤ L) (hm : 0 < m) (hm' : log m ≤ L)
    (hd : 0 < d) (hd' : log d ≤ L) (hp : 0 < p) (hp' : log p ≤ -100*L)
    (hu : 0 < U) (hu' : log U ≤ -100*L) (hz : 0 < Z) (hz' : log Z ≤ -100*L) :
    let p₁ := exp (1-s) * exp (5/16)
    let p₂ := (exp (1-s) + T*Z) * exp (5/16)
    (T*(4*exp (-s/4)) + 4*(d+d)*exp (-s)) +
      (m*(m*(2*((exp (1-s) + T*p)*exp (5/16)))) +
      (T*(m*(U + U)) +
      (m*(T*U) + m*(m*(p₁ + (p₂ + (p₁ + p₂))))))) ≤ exp (-50*L) := by
  intro p₁ p₂
  have h₁ : log p₁ ≤ -95*L := by
    unfold p₁
    rw [log_mul (by positivity) (by positivity),log_exp,log_exp]; linarith
  have h₂ : log p₂ ≤ -95*L := test_failure_budget hL hs ht ht' hz hz'
  have h₃ := test_failure_budget hL hs ht ht' hp hp'
  have h₄ : log (U+U) ≤ -99*L :=
    log_pair_budget hu hu (by linarith) (by linarith)
  have h₅ : log (d+d) ≤ 2*L :=
    log_pair_budget hd hd (by linarith) (by linarith)
  have h₆ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  have h₇ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have hp₁ : 0 < p₁ := by unfold p₁; positivity
  have hp₂ : 0 < p₂ := by unfold p₂; positivity
  have h₈ : log (p₁ + (p₂ + (p₁ + p₂))) ≤ -90*L := by
    repeat' apply log_pair_budget (by positivity) (by positivity)
    all_goals linarith
  rw [log_mul (by positivity) (by positivity),log_exp] at h₃
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_exp]
  repeat' apply log_pair_budget (by positivity) (by positivity)
  all_goals simp (disch := positivity) only [log_mul,log_exp]; linarith
end CausalEraseGatesRaiseLinearAttentionRecall
