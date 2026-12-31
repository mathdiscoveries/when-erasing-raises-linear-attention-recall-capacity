/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.WindowDecay

/-!
# Uniform upper envelope for every load above the converse cutoff
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


theorem uniform_upper_bound {ε δ : ℝ} {r d m w : ℕ → ℕ} {B : ℕ → ℝ}
    (hε : ε ∈ Set.Ioo 0 1) (hd : Tendsto d atTop atTop)
    (hp : ∀ i, (d i:ℝ)^ε ≤ r i ∧ (r i:ℝ) ≤ (d i:ℝ)^(1/ε))
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (erase : Bool) (hB : ∀ i, B i = log ((if erase then min (r i) (d i) else r i : ℕ):ℝ))
    (hm : ∀ i, m i = ⌊(1+δ/2)*(if erase then M_up else M_write) (r i) (d i)⌋₊)
    (hw : ∀ i, w i = ⌊Real.exp ((1/2-δ/16)*B i)⌋₊) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ t in atTop, ∀ N : ℕ, (1+δ)*(if erase then M_up else M_write) (r t) (d t) ≤ N →
      supRecall erase (r t) (d t) N ≤ e t := by
  let k := ε/(1+ε)
  let Q := fun i => (r i:ℝ)*d i
  let L := fun i => log (Q i)
  have he := hε.1
  have hk : 0 < k := by unfold k; positivity
  have dims := growing_dims hε hd hp
  have hbig : Tendsto Q atTop atTop := sample_size_grows hd dims
  have hl : Tendsto L atTop atTop := tendsto_log_atTop.comp hbig
  have hwin := window_growth (k := k) (Q := Q) (L := L) hε hd hp hδ hδ' rfl hk
    (fun _ => rfl) (fun _ => rfl) erase hB hm hw
  obtain ⟨hr,hmg,hg,hx,_,_,hu,hlog⟩ :=
    old_growth (Q := Q) (m := m) hε hd hp (fun _ => rfl)
      (hwin.mono fun _ h => ⟨h.2.2.2.1,h.2.2.2.2.1⟩)
  obtain ⟨θ,H,κ,_,_,A,hθ,hθ',_,hH,_,_,_,_,_,hA,hreg⟩ :=
    old_regular hr hd hmg hg hx hu hlog (a := 1) (η := 1/12) (ρ := 1)
      (by norm_num) le_rfl (by norm_num) le_rfl one_pos
  obtain ⟨ϑ,γ,e,hϑ,_,hγ,hel,hcross⟩ := prefix_crossing hε hd hp hδ hδ' erase hB hm hw
  let C := √(10000+80/θ+80/ϑ)
  have hC : 0 < C := by unfold C; positivity
  have hsq : C^2 = 10000+80/θ+80/ϑ := Real.sq_sqrt (by positivity)
  have hC₁ : 10000 ≤ C^2 := by rw [hsq]; linarith [show 0 < 80/θ by positivity,show 0 < 80/ϑ by positivity]
  have hC₂ : 80 ≤ θ*C^2 := by
    rw [mul_comm,← div_le_iff₀ hθ,hsq]
    linarith [show 0 < 80/ϑ by positivity]
  have hC₃ : 80 ≤ ϑ*C^2 := by
    rw [mul_comm,← div_le_iff₀ hϑ,hsq]
    linarith [show 0 < 80/θ by positivity]
  have hdec : Tendsto (fun t => (L t)^2*Real.exp (-(k*δ/16)*L t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_two] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (k*δ/16) (by positivity)).comp hl
  have hmL := (Real.tendsto_exp_div_pow_atTop 2).comp hl
  have herr := Real.tendsto_exp_neg_atTop_nhds_zero.comp hl
  refine ⟨fun t => e t + ((sampleLaw (r t) (d t) (m t)).real (A t) + 16*Real.exp (-L t)),
    by simpa using hel.add (hA.add (herr.const_mul 16)),?_⟩
  filter_upwards [dims,hwin,hcross,hl.eventually_ge_atTop 1,hmL.eventually_ge_atTop 3360,
    hdec.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/6400)),
    hdec.eventually (ge_mem_nhds (by positivity : 0 < γ/(23040*C)))] with
      t hdim hwins hcx hL hml hs hloss
  intro N hN
  obtain ⟨hsep,hcx'⟩ := hcx N hN
  obtain ⟨hmt,hwt,hbt,hq',hm',hmq,_⟩ := hwins
  have hr' := hdim.1
  have hd' := hdim.2
  have : NeZero (r t) := ⟨by omega⟩
  have : NeZero (d t) := ⟨by omega⟩
  have hQ : 0 < Q t := by unfold Q; positivity
  have hQL : Real.exp (L t) = Q t := Real.exp_log hQ
  have hL' : 0 < L t := by linarith
  have hkd : k*L t ≤ log (d t) := by
    have h := (side_powers hr' hd' hε (hp t)).trans (min_le_right _ _)
    have h' := log_le_log (by positivity) h
    rw [log_rpow (by positivity)] at h'
    exact h'
  obtain ⟨a,R,G,τ,ha,hR,had,hRr,ha',hR',hG,hτ,hτ',hrw,haw,hg',hloss',hwq⟩ :=
    window_decay hL hk hδ hδ' (by omega : 0 < r t) (by omega : 0 < d t)
      hbt hkd erase (hB t) (hw t) hwt hC hs hloss
  have hbig' : 1120*L t ≤ (m t:ℝ) := by
    change 3360 ≤ Real.exp (L t)/(L t)^2 at hml
    rw [hQL,le_div_iff₀ (by positivity)] at hml
    exact (le_div_iff₀ (by positivity : 0 < 3*L t)).mpr
      (by linarith only [hml] : 1120*L t*(3*L t) ≤ Q t) |>.trans hq'
  have hw' : N - (N-w t) = w t := by omega
  have mode : (if erase then (1:ℝ) else 0) ∈ Set.Icc (0:ℝ) 1 := by split <;> simp
  refine finite_converse (κ := κ) (n := N-w t) (by omega) (by omega) rfl hL had hmt hmq hθ hθ' hC₂
    (by exact hH.trans (by norm_num : 1/12*√1/8 ≤ (1:ℝ)/2)) ha hR mode.1 mode.2
    ha' hR' hG hτ hτ' (by rwa [hw']) (by rwa [hw']) hg' hC₁ hϑ hC₃ hRr hC hloss' hbig' ?_
    (by rw [hw',hQL]; exact hwq) (A t) ?_ hcx'
  · rw [hQL]
    exact hm'.trans (div_le_self hQ.le hL)
  intro z hz
  obtain ⟨hflat,hx',hy',_⟩ := hreg t z hz
  exact ⟨by simpa using hflat,hx',hy'⟩

end CausalEraseGatesRaiseLinearAttentionRecall
