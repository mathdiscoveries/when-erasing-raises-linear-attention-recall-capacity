/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.EpochLog

/-!
# Power savings for erase cutoffs, offsets and displacement
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


variable {Q d r μ T N c s u η β g : ℝ}

theorem short_batch_budget (hd : 0 < d) (hr : 0 < r) (hμ : 0 < μ) (ht : 0 < T)
    (hm : 5000000*u ≤ log μ) (h₁ : d ≤ μ^2) (h₂ : r/d ≤ μ^2)
    (hT : T < r/μ) :
    log d ≤ 2*log μ ∧ log T ≤ log d+log μ ∧ log T ≤ log r-5000000*u := by
  have h := log_le_log hd h₁
  have h' := log_le_log (by positivity) h₂
  have hh := log_le_log ht hT.le
  rw [log_pow,Nat.cast_ofNat] at h h'
  rw [log_div hr.ne' hd.ne'] at h'
  rw [log_div hr.ne' hμ.ne'] at hh
  exact ⟨h,by linarith,by linarith⟩

/-- Bounds for `1 + N`, `η`, `β`, `β * T / d` and `β ^ 2 * T / d` in the erase
case of (3.5), on a common logarithmic scale. -/
theorem erase_cutoff_budget (hQ : 0 < Q) (hd : 0 < d) (ht : 0 < T)
    (hs : 0 < s) (hs' : log s ≤ u) (hu : u = c*log Q/1000000) (hu' : 1 ≤ u)
    (h₁ : log d ≤ 2*log μ) (h₂ : log T ≤ log d+log μ)
    (hl : log μ+30000000*u ≤ log T)
    (hn : 0 < N) (hN : log (1+N) ≤ log T-log μ-29000000*u)
    (hη : η = √(Q^(c/100)*(1+N)/d)) (hβ : β = s^2*d*(η/T)) :
    log (1+N) ≤ log d-29000000*u ∧
    0 < η ∧ log η ≤ -14000000*u ∧ η ≤ 1/2 ∧
    0 < β ∧ log β ≤ -14000000*u ∧ 2*β ≤ 1 ∧
    log β + log T - log d ≤ -13000000*u ∧
    2*log β + log T - log d ≤ -27000000*u := by
  have hp : 0 < η := by rw [hη]; positivity
  have hb : 0 < β := by rw [hβ]; positivity
  have he : log η = (10000*u + log (1+N) - log d)/2 := by
    rw [hη,log_sqrt (by positivity),log_div (by positivity) hd.ne',
      log_mul (by positivity) (by positivity),log_rpow hQ]
    linarith
  have hf : log β = 2*log s+log d+(log η-log T) := by
    rw [hβ,log_mul (by positivity) (by positivity),log_mul (by positivity) hd.ne',
      log_pow,Nat.cast_ofNat,log_div hp.ne' ht.ne']
  have h₂' := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  refine ⟨by linarith,hp,by linarith,?_,hb,by linarith,?_,by linarith,by linarith⟩
  · apply (log_le_log_iff hp (by positivity)).mp
    rw [log_div (by norm_num) (by norm_num),log_one]
    linarith
  · apply (log_le_log_iff (by positivity) one_pos).mp
    rw [log_mul (by positivity) hb.ne',log_one]
    linarith

/-- Distance from the identity in the displacement argument, allowing
both the centered and mean parts of the empirical covariance. -/
theorem erase_displacement_budget (hd : 0 < d) (ht : 0 < T) (hs : 0 < s)
    (hg : 0 < g) (hb : 0 < β) (hu : 1 ≤ u) (hs' : log s ≤ u)
    (hβ : log β ≤ -14000000*u) (hβ' : log β + log T - log d ≤ -13000000*u)
    (hg' : log g ≤ 10*u ∨ log g ≤ (log T-log d)/2+10*u) :
    log (√(2*β*(g*s+T/d))) ≤ -6000000*u := by
  rw [log_sqrt (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) hb.ne']
  have h₂ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have hh : log (g*s+T/d) ≤ -12000001*u-log β := by
    apply log_pair_budget (by positivity) (by positivity)
    · rw [log_mul hg.ne' hs.ne']
      rcases hg' with h | h <;> linarith
    · rw [log_div ht.ne' hd.ne']; linarith
  linarith
end CausalEraseGatesRaiseLinearAttentionRecall
