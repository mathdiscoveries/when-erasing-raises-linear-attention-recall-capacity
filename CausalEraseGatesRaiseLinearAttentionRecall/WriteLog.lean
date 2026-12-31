/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.EpochLog

/-!
# Power savings for write cutoffs and weight envelopes
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


variable {Q T d r μ Γ s u N c : ℝ}

theorem initial_write_cutoff (hQ : 0 < Q) (ht : 0 < T)
    (hu : u = c*log Q/1000000) (hT : log Q-125001*u ≤ log T)
    (hΓ : Γ = √(Q^(1-c/2))) :
    0 < Γ ∧ log Γ = log Q/2-250000*u ∧ log (√Q*Γ/T) ≤ -124999*u := by
  have hp : 0 < Γ := by rw [hΓ]; positivity
  have he : log Γ = log Q/2-250000*u := by
    rw [hΓ,log_sqrt (by positivity),log_rpow hQ]
    linarith
  refine ⟨hp,he,?_⟩
  rw [log_div (by positivity) ht.ne',log_mul (by positivity) hp.ne',log_sqrt hQ.le]
  linarith

theorem later_write_cutoff (hr : 0 < r) (hμ : 0 < μ) (ht : 0 < T)
    (hQ : 0 < Q) (he : log Q = log r+log d) (hμ' : 5000000*u ≤ log μ)
    (hu : u = c*log Q/1000000) (hu' : 1 ≤ u)
    (hT : log T ≤ log Q-62500*u) (hT' : r/μ ≤ T)
    (hn : 0 < N) (hN : log (1+N) ≤ log T-log μ-29000000*u)
    (hΓ : Γ = √(Q^(c/100)*(1+N))) :
    0 < Γ ∧ log Γ ≤ log Q/2-250000*u ∧
      log (√Q*Γ/T) ≤ log d/2-10000000*u ∧
      log T + 2*log (√Q*Γ/T) ≤ log Q-10000000*u := by
  have hp : 0 < Γ := by rw [hΓ]; positivity
  have h := log_le_log (by positivity) hT'
  rw [log_div hr.ne' hμ.ne'] at h
  have hg : log Γ = (10000*u + log (1+N))/2 := by
    rw [hΓ,log_sqrt (by positivity),log_mul (by positivity) (by positivity),log_rpow hQ]
    linarith
  rw [log_div (by positivity) ht.ne',log_mul (by positivity) hp.ne',log_sqrt hQ.le]
  exact ⟨hp,by linarith,by linarith,by linarith⟩

/-- One envelope covers unit-offset initial writes and the larger
weights that can occur in the later write batches. -/
theorem write_weight_budget (hd : 10000000*u ≤ log d)
    (hQ : 0 < Q) (ht : 0 < T) (hs : 0 < s) (hs' : log s ≤ u)
    (hu : 1 ≤ u) (hT : log T ≤ log Q-62500*u) (hp : 0 < Γ)
    (ha : log (√Q*Γ/T) ≤ -124999*u ∨
      log (√Q*Γ/T) ≤ log d/2-10000000*u ∧
      log T + 2*log (√Q*Γ/T) ≤ log Q-10000000*u) :
    let R := 4+2*s*(√Q*Γ/T)
    0 < R ∧ log R ≤ log d/2-30000*u ∧ log T+2*log R ≤ log Q-60000*u ∧
      (log (√Q*Γ/T) ≤ -124999*u → R ≤ 5) := by
  intro R
  have h₂ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have h₄ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  have he : log (2*s*(√Q*Γ/T)) = log 2 + log s + log (√Q*Γ/T) := by
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) hs.ne']
  have h : log R ≤ log d/2-30000*u := by
    apply log_pair_budget (by norm_num) (by positivity) (by linarith)
    rcases ha with ha | ha <;> linarith
  have h' : log R ≤ (log Q-60000*u-log T)/2 := by
    apply log_pair_budget (by norm_num) (by positivity) (by linarith)
    rcases ha with ha | ha <;> linarith
  refine ⟨by unfold R; positivity,h,by linarith,fun hA => ?_⟩
  have hh : 2*s*(√Q*Γ/T) ≤ 1 := by
    apply (log_le_log_iff (by positivity) one_pos).mp
    rw [log_one]
    linarith
  unfold R
  linarith
end CausalEraseGatesRaiseLinearAttentionRecall
