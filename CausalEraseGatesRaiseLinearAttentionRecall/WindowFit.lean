/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.CrossingLimit

/-!
# Separation between the old sample and the terminal window
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real



theorem window_fit {ε δ : ℝ} {r d m w : ℕ → ℕ} {B : ℕ → ℝ}
    (hε : ε ∈ Set.Ioo 0 1) (hd : Tendsto d atTop atTop)
    (hp : ∀ i, (d i:ℝ)^ε ≤ r i ∧ (r i:ℝ) ≤ (d i:ℝ)^(1/ε))
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (erase : Bool) (hB : ∀ i, B i = log ((if erase then min (r i) (d i) else r i : ℕ):ℝ))
    (hm : ∀ i, m i = ⌊(1+δ/2)*(if erase then M_up else M_write) (r i) (d i)⌋₊)
    (hw : ∀ i, w i = ⌊Real.exp ((1/2-δ/16)*B i)⌋₊) :
    ∀ᶠ t in atTop, ∀ N : ℕ,
      (1+δ)*(if erase then M_up else M_write) (r t) (d t) ≤ N → m t + w t ≤ N := by
  have dims := growing_dims hε hd hp
  have hq := sample_size_grows hd dims
  have hl := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp hq
  filter_upwards [dims,hq.eventually_gt_atTop 1,
    hl.eventually (gt_mem_nhds (by positivity : 0 < δ/6))] with i hi h₁ h₂
  intro N hN
  let Q := (r i:ℝ)*d i
  let C := (if erase then M_up else M_write) (r i) (d i)
  change 1 < Q at h₁
  change log Q/Q^((1:ℝ)/2) < δ/6 at h₂
  have hQ : 0 < Q := by linarith
  have hL := log_pos h₁
  have hc : Q/(3*log Q) ≤ C := by
    have h := scale_comparisons _ _ hi.1 hi.2
    unfold C
    split
    · exact h.2.2.2.2.2.2.1.le.trans (h.1.trans h.2.1)
    · exact h.2.2.2.2.2.2.1.le
  have hcp : 0 ≤ C := (by positivity : 0 ≤ Q/(3*log Q)).trans hc
  have hB' : B i ≤ log Q := by
    have hr : 2 ≤ r i := hi.1
    have hd' : 2 ≤ d i := hi.2
    rw [hB]
    refine log_le_log (by split <;> positivity) (le_trans (b := (r i:ℝ)) ?_ ?_)
    · split <;> simp
    · exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast (show 1 ≤ d i by omega))
  have hw' : (w i:ℝ) ≤ √Q := by
    rw [hw]
    refine (Nat.floor_le (by positivity)).trans ?_
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hs : √Q ≤ δ/2*C := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (by positivity))
    rw [← Real.sqrt_eq_rpow, div_lt_iff₀ (by positivity)] at h₂
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h₂.le (Real.sqrt_nonneg Q),
      congrArg (fun x => δ*x) (Real.sq_sqrt hQ.le)]
  have hm' : (m i:ℝ) ≤ (1+δ/2)*C := by
    rw [hm]
    exact Nat.floor_le (show 0 ≤ (1+δ/2)*C by positivity)
  change (1+δ)*C ≤ N at hN
  exact_mod_cast (show (m i:ℝ)+w i ≤ N by linarith)

end CausalEraseGatesRaiseLinearAttentionRecall
