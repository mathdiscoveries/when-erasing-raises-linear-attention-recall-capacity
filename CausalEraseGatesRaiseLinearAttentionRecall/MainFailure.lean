/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.ListFailure

/-!
# Summing the main phase error probabilities
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


variable {L s m r d a A R p q z b : ℝ}

set_option maxHeartbeats 800000 in
theorem main_tail_budget (hL : 100 ≤ L) (hs : 10000*L ≤ s)
    (hm : 0 < m) (hm' : log m ≤ L)
    (hr : 0 < r) (hr' : log r ≤ L) (hd : 0 < d) (hd' : log d ≤ L)
    (ha : 10000*L ≤ a)
    (hA : log (2 * exp (-d*A^2/2)) ≤ -4000*L)
    (hR : log (2 * exp (-r*R^2/2)) ≤ -4000*L) :
    let p := (m+1) * ((exp (1-s) + m * (2 * (√2 * exp (-(a/16))))) * exp (5/16))
    let q := 4 * (r + d) * exp (-s) + p + m * (8 * exp (-s/4))
    let z := m * (m * ((2 * exp (-d*A^2/2) + 2 * exp (-r*R^2/2)) +
      (p + (2 * (√2 * exp (-s/4)) + 2 * exp (-(20*L))))))
    log p ≤ -90*L ∧ log q ≤ -80*L ∧ log z ≤ -14*L := by
  intro p q z
  have h₂ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have h₄ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  have h₈ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8)
  have hh : log (2 * (√2 * exp (-(a/16)))) ≤ -100*L := by
    simp (disch := positivity) only [log_mul,log_sqrt,log_exp]; linarith
  have hp : 0 < p := by unfold p; positivity
  have hp' : log p ≤ -90*L := by
    unfold p
    rw [log_mul (by positivity) (by positivity)]
    have h₁ := test_failure_budget (by linarith : 1 ≤ L) hs hm hm' (by positivity) hh
    have h₃ : log (m+1) ≤ 2*L :=
      log_pair_budget hm (by positivity) (by linarith) (by rw [log_one]; linarith)
    linarith
  have hr₁ : log (r+d) ≤ 2*L := log_pair_budget hr hd (by linarith) (by linarith)
  refine ⟨hp',?_,?_⟩
  · unfold q
    repeat' apply log_pair_budget (by positivity) (by positivity)
    all_goals try simp (disch := positivity) only [log_mul,log_exp]
    all_goals linarith
  unfold z
  rw [log_mul hm.ne' (by positivity),log_mul hm.ne' (by positivity)]
  suffices hh' : log ((2 * exp (-d*A^2/2) + 2 * exp (-r*R^2/2)) +
      (p + (2 * (√2 * exp (-s/4)) + 2 * exp (-(20*L))))) ≤ -17*L by linarith
  repeat' apply log_pair_budget (by positivity) (by positivity)
  all_goals first | linarith | (simp (disch := positivity) only [log_mul,log_sqrt,log_exp]; linarith)

theorem main_list_failure_budget {B : ℝ} {D : ℕ}
    (hL : 100 ≤ L) (hm : 0 < m) (hm' : log m ≤ L)
    (hb : 0 < B) (hD : log (((D+1:ℕ):ℝ)+1) ≤ L)
    (hb' : log ((B+1)^(D+1)) ≤ L) (hg : 10*L ≤ D*(b-L))
    (hq : 0 < q) (hq' : log q ≤ -80*L) (hz : 0 < z) (hz' : log z ≤ -14*L) :
    (((D+1:ℕ):ℝ)+1) * ((B+1)^(D+1) * (q+z)) +
      (m * (m^D * (exp (-b)^D + exp (-b)^D)) +
        m * (m * (2 * exp (-(20*(2.2*L/20)))))) ≤ exp (-L/10) := by
  have h₁ := list_count_failure (by linarith : 1 ≤ L) hm hm' hg
  have h₂ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have h₃ : log (q+z) ≤ -13*L := log_pair_budget hq hz (by linarith) (by linarith)
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_exp]
  repeat' apply log_pair_budget (by positivity) (by positivity)
  · rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
    linarith
  · have h := log_le_log (by positivity) h₁
    rw [log_exp] at h
    linarith
  simp (disch := positivity) only [log_mul,log_exp]; linarith
end CausalEraseGatesRaiseLinearAttentionRecall
