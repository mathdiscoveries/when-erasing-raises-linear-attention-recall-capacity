/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.FlatUnion
public import CausalEraseGatesRaiseLinearAttentionRecall.JointLaw
public import CausalEraseGatesRaiseLinearAttentionRecall.Covariance
public import CausalEraseGatesRaiseLinearAttentionRecall.Small

/-!
# Uniform flat matrix bounds under the joint law of keys and values
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory

theorem flat_limit {r d m : ℕ → ℕ}
    (hr : Tendsto r atTop atTop) (hd : Tendsto d atTop atTop)
    (hg : Tendsto (fun n => (m n:ℝ)/d n) atTop atTop)
    (hm : Tendsto (fun n => (m n:ℝ)/((r n:ℝ)*d n)) atTop (𝓝 0))
    {T η : ℝ} (hT : 1 ≤ T) (hη : η ∈ Set.Ioo (0:ℝ) (1/2)) :
    ∃ κ : ℝ, 0 < κ ∧ Tendsto (fun n =>
      (sampleLaw (r n) (d n) (m n)).real
        {z | ((fun i => (z i).1),fun i => (z i).2) ∈ flatFailure (r n) (d n) (m n) T η κ})
      atTop (𝓝 0) := by
  let C := (T+η/16/2)/(η/16/2)
  let c := η/(512*T^2)*(η^2/16)
  let κ := min (η^2/32) (c/8)
  have ht : 0 < T := by linarith
  have he := hη.1
  have hc : 0 < c := by unfold c; positivity
  have hC : 0 < C := by unfold C; positivity
  have dims := (hr.eventually_ge_atTop 2).and (hd.eventually_ge_atTop 2)
  have hQ := sample_size_grows hd dims
  have hsmall := hm.const_mul (2 + log C)
  rw [mul_zero] at hsmall
  have hdec := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (hQ.const_mul_atTop (show 0 < c/4 by positivity))
  obtain ⟨b,_,hb⟩ := covariance_limit hg (η := 1/2) (by constructor <;> norm_num)
  have hlim := hb.add hdec
  rw [zero_add] at hlim
  refine ⟨κ,by unfold κ; positivity,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => measureReal_nonneg) ?_⟩
  filter_upwards [dims,hg.eventually_ge_atTop 1,
    hsmall.eventually (gt_mem_nhds (show (0:ℝ) < c/4 by positivity))] with n hn hdn hs
  have hr' : 0 < r n := by omega
  have hd' : 0 < d n := by omega
  let _ : NeZero (r n) := ⟨hr'.ne'⟩
  let _ : NeZero (d n) := ⟨hd'.ne'⟩
  let _ := spherical_probability (d n)
  have hdm : (d n:ℝ) ≤ m n := (one_le_div (by positivity)).mp hdn
  have hm' : 0 < m n := Nat.cast_pos.mp (lt_of_lt_of_le (Nat.cast_pos.mpr hd') hdm)
  refine (sample_section covariance_closed.measurableSet (flat_open T η κ).measurableSet
    (p := ((d n:ℝ)+2)*(C^(m n)*Real.exp (-(c/2)*(r n*d n)))) (by positivity)
    (fun y hy => flat_union hd' hm' hy hT hη (min_le_left _ _) (min_le_right _ _))).trans
    (add_le_add (measureReal_mono ?_ (measure_ne_top _ _)) ?_)
  · intro y hy h
    exact hy fun x => (h x).1
  change _ ≤ Real.exp (-(c/4*(r n*d n)))
  have hs' : (2 + log C)*m n < c/4*(r n*d n) := by
    change (2+log C)*((m n:ℝ)/((r n:ℝ)*d n)) < c/4 at hs
    rw [← mul_div_assoc] at hs
    exact (div_lt_iff₀ (by positivity)).mp hs
  have hdm' : (d n:ℝ)+2 ≤ Real.exp (2*m n) :=
    le_trans (by linarith [show (1:ℝ) ≤ m n by exact_mod_cast hm']) (Real.add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_right hdm' (by positivity : 0 ≤ C^(m n)*
    Real.exp (-(c/2)*(r n*d n)))).trans ?_
  rw [show C^(m n) = Real.exp (m n*log C) by rw [Real.exp_nat_mul,Real.exp_log hC],
    ← Real.exp_add,← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

end CausalEraseGatesRaiseLinearAttentionRecall
