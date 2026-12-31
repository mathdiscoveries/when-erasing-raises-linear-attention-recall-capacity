/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.PairEstimate
public import CausalEraseGatesRaiseLinearAttentionRecall.Capacity

/-!
# Uniform recall with unit writes through the small-load cutoff
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


variable {r d : ℕ → ℕ}

/-- The finite estimate leaves an error independent of the load. -/
theorem small_load_bound {a b m : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    {L : ℝ} (he : L = log ((a:ℝ)*b)) (hL : 1 ≤ L)
    (hr : 60000*L ≤ a) (hd : 60000*L ≤ b)
    (hm : (m:ℝ) ≤ (a:ℝ)*b / (10*L)) :
    1 - 5 * Real.exp (-(0.1*L)) ≤
      recallProb (r := a) (d := b) (m := m) (fun _ _ => (0,1)) := by
  let _ : NeZero a := ⟨by omega⟩
  let _ : NeZero b := ⟨by omega⟩
  have hq : 0 < (a:ℝ)*b := by positivity
  have hθ : 26 * L^2 / ((a:ℝ)*b) ≤ 1/100 := by
    rw [div_le_iff₀ hq]
    nlinarith [mul_le_mul hr hd (by linarith) (by positivity),sq_nonneg L]
  refine le_trans (sub_le_sub_left ?_ _)
    (pair_union ha hb _ (p := 5 * Real.exp (-2.1*L)) (by positivity)
      (fun _ _ hij => unit_pair hij (by linarith) rfl hθ hm hr hd))
  have hm' := hm.trans (div_le_self hq.le (by linarith : 1 ≤ 10*L))
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm' 2)
    (by positivity : 0 ≤ 5 * Real.exp (-2.1*L))).trans ?_
  have eq : (a:ℝ)*b = Real.exp L := by rw [he,Real.exp_log hq]
  rw [eq, sq, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
  exact le_of_eq (by ring_nf)

theorem sample_size_grows (hd : Tendsto d atTop atTop)
    (dims : ∀ᶠ n in atTop, 2 ≤ r n ∧ 2 ≤ d n) :
    Tendsto (fun n => (r n : ℝ) * d n) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_natCast_atTop_atTop.comp hd)
  filter_upwards [dims] with n hn
  exact le_mul_of_one_le_left (Nat.cast_nonneg (d n))
    (by exact_mod_cast (show 1 ≤ r n from le_trans (by decide) hn.1))

/-- Polynomial aspect ratios suffice for both cap exceptions to be negligible. -/
theorem small_load_uniform {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) (hd : Tendsto d atTop atTop)
    (hp : ∀ n, (d n : ℝ) ^ ε ≤ (r n : ℝ) ∧ (r n : ℝ) ≤ (d n : ℝ) ^ (1 / ε)) :
    Tendsto (fun n => sInf {p : ℝ | ∃ m : ℕ, 2 ≤ m ∧
      (m : ℝ) ≤ (r n:ℝ)*d n / (10*log ((r n:ℝ)*d n)) ∧
      p = recallProb (r := r n) (d := d n) (m := m) (fun _ _ => (0,1))}) atTop (𝓝 1) := by
  have dims := growing_dims hε hd hp
  let Q (n : ℕ) := (r n:ℝ)*d n
  have hL : Tendsto (fun n => log (Q n)) atTop atTop :=
    tendsto_log_atTop.comp (sample_size_grows hd dims)
  have hB : Tendsto (fun n => Q n / (10*log (Q n))) atTop atTop := by
    refine ((baseline_grows hd dims).const_mul_atTop (by norm_num : (0:ℝ) < 3/10)).congr' ?_
    filter_upwards with n
    change 3/10 * (Q n / (3*log (Q n))) = _
    rw [div_mul_eq_div_div,div_mul_eq_div_div]
    ring
  have hE := (tendsto_const_nhds (x := (1:ℝ))).sub
    ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (hL.const_mul_atTop (by norm_num : (0:ℝ) < 0.1))).const_mul 5)
  rw [mul_zero,sub_zero] at hE
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hE tendsto_const_nhds ?_ ?_
  · filter_upwards [dims,hB.eventually_ge_atTop 2,hL.eventually_ge_atTop 1,
      (log_side_limit hε hd hp).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/60000))]
      with n hn hb hl hs
    have hm : 0 < ((min (r n) (d n):ℕ):ℝ) :=
      Nat.cast_pos.mpr (lt_min (by have := hn.1; omega) (by have := hn.2; omega))
    have ht := (div_lt_iff₀ hm).mp hs
    rw [Nat.cast_min] at ht
    have hh : 60000*log (Q n) ≤ min (r n:ℝ) (d n:ℝ) := by unfold Q; linarith
    refine le_csInf ⟨_,2,le_rfl,by simpa [Q] using hb,rfl⟩ ?_
    rintro _ ⟨m,_,hm',rfl⟩
    exact small_load_bound hn.1 hn.2 rfl hl (le_min_iff.mp hh).1 (le_min_iff.mp hh).2 hm'
  filter_upwards [dims,hB.eventually_ge_atTop 2] with n hn hb
  refine le_trans (csInf_le ⟨0, ?_⟩ ⟨2,le_rfl,by simpa [Q] using hb,rfl⟩)
    (prob_bounds hn.1 hn.2 _).2
  rintro _ ⟨k,_,_,rfl⟩
  exact (prob_bounds hn.1 hn.2 _).1

end CausalEraseGatesRaiseLinearAttentionRecall
