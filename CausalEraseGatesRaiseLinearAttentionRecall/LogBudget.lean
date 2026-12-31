/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.EpochTypes

/-!
# Logarithmic bounds for the epoch parameters
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


variable {x y z u : ℝ}

/-- A sum costs at most one extra log unit above its larger summand. -/
theorem log_pair_budget (hx : 0 < x) (hy : 0 < y)
    (ha : log x ≤ z - 1) (hb : log y ≤ z - 1) : log (x+y) ≤ z := by
  have h : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₁ := (log_le_iff_le_exp hx).mp ha
  have h₂ := (log_le_iff_le_exp hy).mp hb
  have h₃ := log_le_log (add_pos hx hy)
    (show x+y ≤ 2*exp (z-1) by linarith)
  rw [log_mul (by norm_num) (by positivity),log_exp] at h₃
  linarith

/-- For fixed positive c the unit u used to absorb logarithmic factors
eventually dominates both a constant and the log of the tail parameter. -/
theorem log_budget_eventual {c : ℝ} (hc : 0 < c) (A : ℝ) :
    ∀ᶠ Q : ℝ in atTop, A ≤ c*log Q/1000000 ∧
      log (10000*log Q) ≤ c*log Q/1000000 := by
  have h := (tendsto_log_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 10000))
  have ht : Tendsto (fun Q => c*log Q/1000000) atTop atTop := by
    simpa [mul_div_assoc,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using
      tendsto_log_atTop.const_mul_atTop (by positivity : 0 < c/1000000)
  filter_upwards [ht.eventually_ge_atTop A, tendsto_log_atTop.eventually_gt_atTop 0,
    ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero.comp h).eventually
      (gt_mem_nhds (by positivity : 0 < c/10000000000))] with Q h₁ h₂ h₃
  change log (10000*log Q) / (10000*log Q)^(1:ℝ) < c/10000000000 at h₃
  rw [rpow_one,div_lt_iff₀ (by positivity)] at h₃
  exact ⟨h₁,by linarith⟩

/-- Logarithmic form of the lower load and aspect bounds in (3.1).
The same budget accounts for polylogarithmic factors in (3.5). -/
theorem log_budget_data {Q r d m μ c δ κ : ℝ}
    (hr : 0 < r) (hd : 0 < d) (hQ : 1 < Q) (he : Q = r*d)
    (hk : Q^κ ≤ min r d) (hc : c ≤ κ/10) (hc' : c ≤ δ/200)
    (hμ : 1 < μ) (hμ' : min r d ≤ μ^2)
    (hm : Q/(10*log Q) < m) (hm' : m ≤ Q)
    (hu : u = c*log Q/1000000) (hL : log (10000*log Q) ≤ u) :
    log Q = log r + log d ∧ 10000000*u ≤ log r ∧ 10000000*u ≤ log d ∧
    5000000*u ≤ log μ ∧ 200000000*u ≤ δ*log Q ∧
    0 < m ∧ log Q-u ≤ log m ∧ log m ≤ log Q := by
  have hp : 0 < Q := by linarith
  have hl := log_pos hQ
  have hm₀ : 0 < m := lt_trans (by positivity) hm
  have hk' := log_le_log (by positivity) hk
  rw [log_rpow hp] at hk'
  have hmin : 0 < min r d := lt_min hr hd
  have hd' := log_le_log hmin (min_le_right r d)
  have hr' := log_le_log hmin (min_le_left r d)
  have hμ₀ : 0 < μ := by linarith
  have hb := log_le_log hmin hμ'
  rw [log_pow,Nat.cast_ofNat] at hb
  have hn := log_le_log (by positivity) hm.le
  rw [log_div hp.ne' (by positivity)] at hn
  have hs := log_le_log (by positivity : 0 < 10*log Q)
    (show 10*log Q ≤ 10000*log Q by linarith)
  refine ⟨by rw [he,log_mul hr.ne' hd.ne'],?_,?_,?_,?_,hm₀,?_,log_le_log hm₀ hm'⟩ <;>
    linarith [mul_le_mul_of_nonneg_right hc hl.le,mul_le_mul_of_nonneg_right hc' hl.le]
end CausalEraseGatesRaiseLinearAttentionRecall
