/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Scales

/-!
# Growth of dimensions and load scales under the polynomial bounds
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


variable {ε : ℝ} {r d : ℕ → ℕ}

theorem growing_dims (hε : ε ∈ Set.Ioo 0 1) (hd : Tendsto d atTop atTop)
    (hp : ∀ n, (d n : ℝ) ^ ε ≤ (r n : ℝ) ∧ (r n : ℝ) ≤ (d n : ℝ) ^ (1 / ε)) :
    ∀ᶠ n in atTop, 2 ≤ r n ∧ 2 ≤ d n := by
  have D : Tendsto (fun n => (d n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hd
  have R := (tendsto_rpow_atTop hε.1).comp D
  filter_upwards [R.eventually_ge_atTop 2, hd.eventually_ge_atTop 2] with n hn h
  exact ⟨by exact_mod_cast (show (2 : ℝ) ≤ r n from hn.trans (hp n).1), h⟩

theorem log_side_limit (hε : ε ∈ Set.Ioo 0 1) (hd : Tendsto d atTop atTop)
    (hp : ∀ n, (d n : ℝ) ^ ε ≤ (r n : ℝ) ∧ (r n : ℝ) ≤ (d n : ℝ) ^ (1 / ε)) :
    Tendsto (fun n => log ((r n : ℝ) * d n) / (min (r n) (d n) : ℕ)) atTop (𝓝 0) := by
  have D : Tendsto (fun n => (d n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hd
  have H := ((isLittleO_log_rpow_atTop hε.1).tendsto_div_nhds_zero.comp D).const_mul (1 / ε + 1)
  rw [mul_zero] at H
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H ?_ ?_
  · filter_upwards [growing_dims hε hd hp] with n hn
    rw [log_mul (by have := hn.1; positivity) (by have := hn.2; positivity)]
    exact div_nonneg (add_nonneg (dim_log_pos hn.1).le (dim_log_pos hn.2).le) (by positivity)
  filter_upwards [growing_dims hε hd hp] with n hn
  have hr := hn.1
  have hd' := hn.2
  have hh : (1 : ℝ) ≤ d n := by exact_mod_cast (show 1 ≤ d n by omega)
  have h := log_le_log (by positivity) (hp n).2
  rw [log_rpow (by positivity)] at h
  change _ ≤ (1 / ε + 1) * (log (d n) / (d n : ℝ) ^ ε)
  rw [log_mul (by positivity) (by positivity), Nat.cast_min, ← mul_div_assoc]
  have hdlog := dim_log_pos hd'
  have hε' := hε.1
  exact div_le_div₀ (by positivity) (by linarith) (by positivity)
    (le_min (hp n).1 (rpow_le_self_of_one_le hh hε.2.le))

theorem baseline_grows (hd : Tendsto d atTop atTop)
    (dims : ∀ᶠ n in atTop, 2 ≤ r n ∧ 2 ≤ d n) :
    Tendsto (fun n => (r n : ℝ) * d n / (3 * log ((r n : ℝ) * d n))) atTop atTop := by
  have D : Tendsto (fun n => (d n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hd
  have Q : Tendsto (fun n => (r n : ℝ) * d n) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ D
    filter_upwards [dims] with n hn
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast (show 1 ≤ r n from le_trans (by decide) hn.1))
  have H : Tendsto (fun n => log ((r n : ℝ) * d n) / ((r n : ℝ) * d n)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Q, ?_⟩
    filter_upwards [Q.eventually_gt_atTop 1] with n hn
    exact div_pos (log_pos hn) (zero_lt_one.trans hn)
  apply (H.inv_tendsto_nhdsGT_zero.atTop_div_const (by norm_num : (0 : ℝ) < 3)).congr'
  filter_upwards with n
  simp [div_div, mul_comm]

theorem write_grows (hd : Tendsto d atTop atTop)
    (dims : ∀ᶠ n in atTop, 2 ≤ r n ∧ 2 ≤ d n) :
    Tendsto (fun n => M_write (r n) (d n)) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (baseline_grows hd dims)
  filter_upwards [dims] with n hn
  exact (scale_comparisons _ _ hn.1 hn.2).2.2.2.2.2.2.1.le

theorem low_grows (hd : Tendsto d atTop atTop)
    (dims : ∀ᶠ n in atTop, 2 ≤ r n ∧ 2 ≤ d n) :
    Tendsto (fun n => M_low (r n) (d n)) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (write_grows hd dims)
  filter_upwards [dims] with n hn
  exact (scale_comparisons _ _ hn.1 hn.2).1

end CausalEraseGatesRaiseLinearAttentionRecall
