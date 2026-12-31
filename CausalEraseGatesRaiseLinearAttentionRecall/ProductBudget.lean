/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.EraseBudget

/-!
# Numerical bounds for the erase product tests
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


variable {T u d s L U β δ p : ℝ}

theorem erase_tail_budget (hL : 1 ≤ L) (h : 10000*L ≤ s) :
    log (4*exp (-s/4) + (√2*exp (-s/4)+√2*exp (-s/4))) ≤ -100*L := by
  have h₂ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have h₄ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  apply log_pair_budget (by positivity) (by positivity)
  · rw [log_mul (by positivity) (by positivity),log_exp]; linarith
  · apply log_pair_budget (by positivity) (by positivity) <;>
      rw [log_mul (by positivity) (by positivity),log_sqrt (by positivity),log_exp] <;>
      linarith

set_option maxHeartbeats 600000 in
theorem erase_product_budget (hu : 1 ≤ u) (hd : 10000000*u ≤ log d)
    (hd' : log d ≤ L) (ht : 1 ≤ T) (ht' : log T ≤ L)
    (hb : 0 < β) (hb' : 2*log β+log T-log d ≤ -27000000*u)
    (hz : 0 < δ) (hz' : log δ ≤ u-log d/2) (hz'' : -log d/2 ≤ log δ)
    (hU : 0 < U) (hU' : log U ≤ log d/2+u)
    (hp : 0 < p) (hp' : log p ≤ -100*L) :
    let a := exp (log d/2-20000*u)
    2*β*(δ*U)*(2*1) ≤ a/4 ∧
    T*((2*β*(δ*U)*(2*1))^2 + p*(2*U)^2) ≤ (a/4)^2 ∧
    T*((2*β*(δ*U)*(2*δ))^2 + p*(2*U)^2) ≤ (a*δ/4)^2 := by
  intro a
  have h₁ : log a = log d/2-20000*u := log_exp _
  have h₂ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have hL : 100*u ≤ L := by linarith
  have ha : 0 < a := exp_pos _
  have hB : log (2*U) ≤ 4*L := by rw [log_mul (by positivity) hU.ne']; linarith
  have h (z : ℝ) (hz : 0 < z) :
      log T + 2*log (2*β*(δ*U)*(2*z)) ≤ 2*log (a*z)-2000*u := by
    simp (disch := positivity) only [log_mul]
    linarith
  have h₀ := h 1 one_pos
  rw [mul_one a] at h₀
  have h' := noise_budget hu hL ht ht' (by positivity) ha (by positivity)
    (by positivity) h₀ (by linarith) hp' hB
  rw [mul_add T,mul_add T]
  exact ⟨h'.1,h'.2,(noise_budget hu hL ht ht' (by positivity) (mul_pos ha hz)
    hp (by positivity) (h δ hz) (by rw [log_mul ha.ne' hz.ne']; linarith) hp' hB).2⟩

/-- Covariance parameter used in the displacement bound. -/
theorem covariance_budget (hu : 1 ≤ u) (ht : 0 < T) (hd : 0 < d) :
    let g := 128 + 128*√(T/d)
    128 ≤ g ∧ T/d ≤ g^2/48 ∧
      (log g ≤ 10*u ∨ log g ≤ (log T-log d)/2+10*u) := by
  intro g
  have hs := sq_sqrt (show 0 ≤ T/d by positivity)
  have h₂ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have h₀ : log 128 ≤ 7 := by
    rw [show (128:ℝ) = 2^7 by norm_num,log_pow]
    norm_num
    linarith
  have h₁ : log (128*√(T/d)) = log 128+(log T-log d)/2 := by
    rw [log_mul (by positivity) (by positivity),log_sqrt (by positivity),log_div ht.ne' hd.ne']
  unfold g
  refine ⟨le_add_of_nonneg_right (by positivity),?_,?_⟩
  · nlinarith [sqrt_nonneg (T/d),sq_nonneg (√(T/d))]
  · rcases le_total (log T) (log d) with h | h
    · exact Or.inl (log_pair_budget (by positivity) (by positivity) (by linarith) (by linarith))
    · exact Or.inr (log_pair_budget (by positivity) (by positivity) (by linarith) (by linarith))
end CausalEraseGatesRaiseLinearAttentionRecall
