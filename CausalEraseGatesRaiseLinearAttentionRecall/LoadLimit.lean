/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.RepairProbability
public import CausalEraseGatesRaiseLinearAttentionRecall.Small

/-!
# Uniform lower limits from the two load ranges
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real



/-- The rounding and batch-count constraints involve only the dimension product
once the aspect and slack parameters have been fixed. -/
theorem large_load_eventual {ε δ : ℝ} (hε : ε ∈ Set.Ioo (0:ℝ) 1)
    (hδ : δ ∈ Set.Ioc (0:ℝ) (1/2)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ Q : ℝ in atTop,
      ∀ (r d m : ℕ) (erase : Bool), 2 ≤ r → 2 ≤ d →
      (d:ℝ)^ε ≤ r ∧ (r:ℝ) ≤ (d:ℝ)^(1/ε) → Q = (r:ℝ)*d →
      Q/(10*log Q) < m → (m:ℝ) ≤ (1-δ)*(if erase then M_low else M_write) r d →
      1-exp (-400*(c*log Q/1000000)) ≤ supRecall erase r d m := by
  let c := min (ε/(1+ε)/10) (min (δ/200) (min (1/100) ((δ/100)^2/2)))
  let N := ⌈24/δ⌉₊
  let D := ⌈20/δ⌉₊
  have he := hε.1
  have hd := hδ.1
  have hc : 0 < c := by unfold c; positivity
  have h₁ : c ≤ ε/(1+ε)/10 := min_le_left _ _
  have h₂ : c ≤ δ/200 := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : c ≤ min (1/100) ((δ/100)^2/2) := (min_le_right _ _).trans (min_le_right _ _)
  let u (Q : ℝ) := c*log Q/1000000
  have hu : Tendsto u atTop atTop :=
    (tendsto_log_atTop.const_mul_atTop hc).atTop_div_const (by norm_num)
  have hsmall : Tendsto (fun Q => exp (-u Q)) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp hu
  have hslack : Tendsto (fun Q => (((N+1:ℕ):ℝ)+2)*(2*exp (-10*u Q))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul,mul_zero] using
      ((tendsto_exp_neg_atTop_nhds_zero.comp (hu.const_mul_atTop
        (by norm_num : (0:ℝ) < 10))).const_mul 2).const_mul (((N+1:ℕ):ℝ)+2)
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),tendsto_log_atTop.eventually_ge_atTop 1,
    log_budget_eventual hc 10,hu.eventually_ge_atTop (log (D+1:ℕ)),
    hsmall.eventually (gt_mem_nhds (by positivity : 0 < δ/100)),
    (tendsto_exp_atTop.comp hu).eventually_ge_atTop (((N+1:ℕ):ℝ)+1),
    hslack.eventually (gt_mem_nhds (by positivity : 0 < δ/100)),epoch_conditions hc N]
    with Q hQ hL hb hD ht hN hs hE
  intro r d m erase hr hd' hp heq hm hl
  exact repair_probability erase hr hd' hε hp heq hQ hL ⟨hc,(le_min_iff.mp h₃).1⟩ h₁ h₂
    (le_min_iff.mp h₃).2 hδ rfl (Nat.le_ceil _) hb.1 rfl hb.2 hD ht.le hN hs.le hE.1 hE.2 hm hl

variable {ε : ℝ} {r d : ℕ → ℕ}

theorem cutoff_grows (hd : Tendsto d atTop atTop)
    (dims : ∀ᶠ n in atTop, 2 ≤ r n ∧ 2 ≤ d n)
    (erase : Bool) {δ : ℝ} (hδ : δ < 1) :
    Tendsto (fun n => (1-δ)*(if erase then M_low else M_write) (r n) (d n)) atTop atTop := by
  cases erase
  · exact (write_grows hd dims).const_mul_atTop (sub_pos.mpr hδ)
  · exact (low_grows hd dims).const_mul_atTop (sub_pos.mpr hδ)

theorem lower_limit (hε : ε ∈ Set.Ioo (0:ℝ) 1) (hd : Tendsto d atTop atTop)
    (hp : ∀ i, (d i:ℝ)^ε ≤ r i ∧ (r i:ℝ) ≤ (d i:ℝ)^(1/ε))
    (erase : Bool) (δ : ℝ) (hδ : δ ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (fun n => sInf {p : ℝ | ∃ m : ℕ, 2 ≤ m ∧
      (m:ℝ) ≤ (1-δ)*(if erase then M_low else M_write) (r n) (d n) ∧
      p = supRecall erase (r n) (d n) m}) atTop (𝓝 1) := by
  have dims := growing_dims hε hd hp
  have hg := cutoff_grows hd dims erase hδ.2
  let Q (n : ℕ) := (r n:ℝ)*d n
  have hQ : Tendsto Q atTop atTop := sample_size_grows hd dims
  obtain ⟨c,hc,hlarge⟩ := large_load_eventual hε (δ := min δ (1/2))
    ⟨lt_min hδ.1 (by norm_num),min_le_right _ _⟩
  have hu : Tendsto (fun n => c*log (Q n)/1000000) atTop atTop :=
    ((tendsto_log_atTop.comp hQ).const_mul_atTop hc).atTop_div_const (by norm_num)
  have hE : Tendsto (fun n => 1-exp (-400*(c*log (Q n)/1000000))) atTop (𝓝 1) := by
    simpa only [Function.comp_def,neg_mul,sub_zero] using
      (tendsto_const_nhds (x := (1:ℝ))).sub
        (tendsto_exp_neg_atTop_nhds_zero.comp (hu.const_mul_atTop (by norm_num : (0:ℝ) < 400)))
  have hmin := (small_load_uniform hε hd hp).min hE
  rw [min_self] at hmin
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin tendsto_const_nhds ?_ ?_
  · filter_upwards [dims,hg.eventually_ge_atTop 2,hQ.eventually hlarge] with n hn hb hl
    refine le_csInf ⟨_,2,le_rfl,by simpa using hb,rfl⟩ ?_
    rintro _ ⟨m,hm,hm',rfl⟩
    rcases le_or_gt (m:ℝ) (Q n/(10*log (Q n))) with hsmall|hbig
    · have had : Admissible (r := r n) (d := d n) (m := m) erase (fun _ _ => (0,1)) := by
        intro i
        exact ⟨measurable_const,fun _ => ⟨⟨le_rfl,zero_le_one⟩,fun _ => rfl⟩⟩
      refine le_trans (min_le_left _ _) ?_
      refine le_trans (csInf_le ⟨0,?_⟩ ⟨m,hm,hsmall,rfl⟩) (prob_le_sup hn.1 hn.2 had)
      rintro _ ⟨k,_,_,rfl⟩
      exact (prob_bounds hn.1 hn.2 _).1
    refine (min_le_right _ _).trans (hl _ _ _ erase hn.1 hn.2 (hp n) rfl hbig ?_)
    have hz := nonneg_of_mul_nonneg_right ((Nat.cast_nonneg m).trans hm') (sub_pos.mpr hδ.2)
    exact hm'.trans (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (min_le_left _ _) _) hz)
  filter_upwards [dims,hg.eventually_ge_atTop 2] with n hn hb
  refine le_trans (csInf_le ⟨0, ?_⟩ ⟨2,le_rfl,by simpa using hb,rfl⟩)
    (sup_bounds hn.1 hn.2 erase 2).2
  rintro _ ⟨k,_,_,rfl⟩
  exact (sup_bounds hn.1 hn.2 erase k).1

end CausalEraseGatesRaiseLinearAttentionRecall
