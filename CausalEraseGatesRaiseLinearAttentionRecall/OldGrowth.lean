/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.WindowGrowth

/-!
# Old-sample growth for the covariance, projection, cap and neighbour estimates
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


variable {ε δ k σ : ℝ} {r d m w : ℕ → ℕ} {B L Q : ℕ → ℝ}

theorem old_growth
    (hε : ε ∈ Set.Ioo 0 1) (hd : Tendsto d atTop atTop)
    (hp : ∀ i, (d i:ℝ)^ε ≤ r i ∧ (r i:ℝ) ≤ (d i:ℝ)^(1/ε))
    (hQ : ∀ i, Q i = (r i:ℝ)*d i)
    (hm : ∀ᶠ i in atTop, Q i/(3*log (Q i)) ≤ m i ∧ (m i:ℝ) ≤ Q i/log (Q i)) :
    Tendsto r atTop atTop ∧ Tendsto m atTop atTop ∧
    Tendsto (fun i => (m i:ℝ)/d i) atTop atTop ∧
    Tendsto (fun i => (m i:ℝ)/r i) atTop atTop ∧
    Tendsto (fun i => (d i:ℝ)/m i) atTop (𝓝 0) ∧
    Tendsto (fun i => Q i/m i) atTop atTop ∧
    Tendsto (fun i => (m i:ℝ)/Q i) atTop (𝓝 0) ∧
    Tendsto (fun i => log ((m i:ℝ)+1)/(min (r i) (d i):ℕ)) atTop (𝓝 0) := by
  have dims := growing_dims hε hd hp
  have hq : Tendsto Q atTop atTop := (sample_size_grows hd dims).congr (fun i => (hQ i).symm)
  have hl := tendsto_log_atTop.comp hq
  have hr : Tendsto r atTop atTop := by
    have h := (tendsto_rpow_atTop hε.1).comp (tendsto_natCast_atTop_atTop.comp hd)
    exact tendsto_natCast_atTop_iff.mp (tendsto_atTop_mono' _
      (Eventually.of_forall (fun i => (hp i).1)) h)
  have hmt : Tendsto m atTop atTop := by
    apply tendsto_natCast_atTop_iff (R := ℝ) |>.mp
    refine tendsto_atTop_mono' _ ?_ (baseline_grows hd dims)
    filter_upwards [hm] with i hi
    rw [← hQ]
    exact hi.1
  have good := dims.and ((hl.eventually_ge_atTop 2).and (hm.and (hmt.eventually_gt_atTop 0)))
  have hs : Tendsto (fun i => log (Q i)/(min (r i) (d i):ℕ)) atTop (𝓝 0) := by
    simp_rw [hQ]
    exact log_side_limit hε hd hp
  have hs' : Tendsto (fun i => log (Q i)/(min (r i) (d i):ℕ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hs,?_⟩
    filter_upwards [good] with i hi
    obtain ⟨⟨hr',hd'⟩,hl',_⟩ := hi
    exact div_pos (by exact (by norm_num : (0:ℝ) < 2).trans_le hl') (by positivity)
  have hratio := hs'.inv_tendsto_nhdsGT_zero.atTop_div_const (by norm_num : (0:ℝ) < 3)
  have he : ∀ᶠ i in atTop, (log (Q i)/(min (r i) (d i):ℕ))⁻¹/3 ≤
      min ((m i:ℝ)/d i) ((m i:ℝ)/r i) := by
    filter_upwards [good] with i hi
    obtain ⟨⟨hr',hd'⟩,hl',⟨ha,_⟩,_⟩ := hi
    change 2 ≤ log (Q i) at hl'
    have hpos : 0 < log (Q i) := by linarith
    rw [inv_div,div_div,mul_comm (log (Q i)),Nat.cast_min]
    rw [div_le_iff₀ (by positivity)] at ha
    have hb := (hQ i).symm.le.trans ha
    apply le_min
    · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans hb
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
      ((mul_comm _ _).le.trans hb)
  have hmd := tendsto_atTop_mono' _ (he.mono fun i hi => hi.trans (min_le_left _ _)) hratio
  have hmr := tendsto_atTop_mono' _ (he.mono fun i hi => hi.trans (min_le_right _ _)) hratio
  have hu : Tendsto (fun i => Q i/m i) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ hl
    filter_upwards [good] with i hi
    obtain ⟨_,hl',⟨_,ha⟩,hm'⟩ := hi
    change 2 ≤ log (Q i) at hl'
    rw [le_div_iff₀ (by linarith)] at ha
    exact (le_div_iff₀' (by positivity)).mpr ha
  refine ⟨hr,hmt,hmd,hmr,by simpa only [Pi.inv_def,inv_div] using hmd.inv_tendsto_atTop,hu,
    by simpa only [Pi.inv_def,inv_div] using hu.inv_tendsto_atTop,?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    (Eventually.of_forall fun i => div_nonneg (Real.log_nonneg (by simp)) (by positivity)) ?_
  filter_upwards [good,hq.eventually_ge_atTop 2] with i hi hqi
  obtain ⟨_,hl',⟨_,ha⟩,hm'⟩ := hi
  have hb := ha.trans (div_le_div_of_nonneg_left (by linarith) (by norm_num) hl')
  exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by linarith)) (by positivity)

end CausalEraseGatesRaiseLinearAttentionRecall
