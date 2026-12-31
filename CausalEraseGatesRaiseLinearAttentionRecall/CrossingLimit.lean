/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.MissBound
public import CausalEraseGatesRaiseLinearAttentionRecall.WindowGap
public import CausalEraseGatesRaiseLinearAttentionRecall.CrossingInputs

/-!
# Proposition 4.1 for arbitrary measurable matrices unchanged by resampling the late window
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
open scoped InnerProductSpace RealInnerProductSpace Matrix.Norms.Frobenius

/-- In either converse regime, the crossing failure probability for a nonzero matrix
is bounded unconditionally by a sequence tending to zero, uniformly in the total load,
choice of disjoint old indices and window, and matrix rule determined outside that window. -/
theorem crossing_limit {ε δ : ℝ} {r d m w : ℕ → ℕ} {B : ℕ → ℝ}
    (hε : ε ∈ Set.Ioo 0 1) (hd : Tendsto d atTop atTop)
    (hp : ∀ i, (d i:ℝ)^ε ≤ r i ∧ (r i:ℝ) ≤ (d i:ℝ)^(1/ε))
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (erase : Bool) (hB : ∀ i, B i = log ((if erase then min (r i) (d i) else r i : ℕ):ℝ))
    (hm : ∀ i, m i = ⌊(1+δ/2)*(if erase then M_up else M_write) (r i) (d i)⌋₊)
    (hw : ∀ i, w i = ⌊Real.exp ((1/2-δ/16)*B i)⌋₊) :
    ∃ (ϑ γ : ℝ) (e : ℕ → ℝ), 0 < ϑ ∧ ϑ ≤ 1/200 ∧ 0 < γ ∧ Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ t in atTop, ∀ {N : ℕ} (f : Fin (m t) → Fin N) (J : Finset (Fin N))
      (S : Sample (r t) (d t) N → Matrix (Fin (r t)) (Fin (d t)) ℝ),
      Function.Injective f → (∀ i, f i ∉ J) → J.card = w t →
      (∀ i j, Measurable fun z => S z i j) →
      (∀ z x : Sample (r t) (d t) N, S (fun i => if i ∈ J then x i else z i) = S z) →
      (sampleLaw (r t) (d t) N).real {z : Sample (r t) (d t) N | 0 < ‖S z‖ ∧ ¬ ∃ i : Fin (m t),
      |(z (f i)).2.val ⬝ᵥ (S z *ᵥ (z (f i)).1.val)| ≤ 2/√ϑ*‖S z‖/√(m t) ∧
      ((r t):ℝ)*(∑ b, ((S z)ᵀ *ᵥ (z (f i)).2.val) b ^ 2) ≤ 2*‖S z‖^2/ϑ ∧
      ∃ j ∈ J, 0 ≤ ⟪(z (f i)).1.val,(z j).1.val⟫_ℝ ∧
        (z (f i)).2.val ⬝ᵥ (S z *ᵥ (z (f i)).1.val) + γ*√(log (((r t):ℝ)*(d t))/(((r t):ℝ)*(d t)))*‖S z‖ ≤
          (z j).2.val ⬝ᵥ (S z *ᵥ (z (f i)).1.val)} ≤ e t := by
  let k := ε/(1+ε)
  let σ := k*δ/100
  let η := δ/100
  let Q := fun i => (r i:ℝ)*d i
  let L := fun i => log (Q i)
  have he := hε.1
  have hk : 0 < k := by unfold k; positivity
  have hk' : k ≤ 1 := (div_le_iff₀ (by positivity : 0 < 1+ε)).mpr (by linarith)
  have hs : 0 < σ := by unfold σ; positivity
  have hη : 0 < η := by unfold η; positivity
  have hη' : η ≤ 1/12 := by unfold η; linarith
  have ha : 0 < k/1000 := by positivity
  have ha' : k/1000 ≤ 1 := by linarith
  have hρ : 0 < k/20 := by positivity
  have hwin := window_growth (k := k) (Q := Q) (L := L) hε hd hp hδ hδ' rfl hs
    (fun _ => rfl) (fun _ => rfl) erase hB hm hw
  obtain ⟨hr,hmg,hg,hx,hdm,hQ,hu,hlog⟩ :=
    old_growth (Q := Q) (m := m) hε hd hp (fun _ => rfl)
      (hwin.mono fun _ h => ⟨h.2.2.2.1,h.2.2.2.2.1⟩)
  obtain ⟨ϑ,H,κ,c,q,A,hϑ,hϑ',hH,hH',hκ,hκ',hc,hc',hq,hA,hreg⟩ :=
    old_regular hr hd hmg hg hx hu hlog ha ha' hη hη' hρ
  have hbig : Tendsto Q atTop atTop := sample_size_grows hd (growing_dims hε hd hp)
  have hl : Tendsto L atTop atTop := tendsto_log_atTop.comp hbig
  have hi := crossing_inputs (B := B) (w := w) (d := d) (η := η) (σ := σ)
    hr hdm hQ hl hδ hδ' hk hk' hη le_rfl rfl hϑ hq (by linarith)
    (hwin.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2.2⟩)
  have herr : Tendsto (fun i => Real.exp (-Real.exp (σ*L i))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (Real.tendsto_exp_atTop.comp (hl.const_mul_atTop hs))
  have hn : Tendsto (fun i => ((min (r i) (d i):ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (show Tendsto (fun i => min (r i) (d i)) atTop atTop from
      tendsto_atTop.2 fun b => (hr.eventually_ge_atTop b).and (hd.eventually_ge_atTop b)
        |>.mono fun _ h => le_min h.1 h.2)
  refine ⟨ϑ,√(η*(k/1000)/(1+1/η)),fun i => (sampleLaw (r i) (d i) (m i)).real (A i) +
    Real.exp (-Real.exp (σ*L i)), hϑ, hϑ', by positivity, by simpa using hA.add herr, ?_⟩
  filter_upwards [growing_dims hε hd hp,hwin,hi,hbig.eventually_gt_atTop 1,
    (hn.const_mul_atTop hκ).eventually_ge_atTop 2] with t hdim hsize hin hbig' hn'
  intro N f J S hf hj hw' hS hst
  have : NeZero (r t) := ⟨by have := hdim.1; omega⟩
  have : NeZero (d t) := ⟨by have := hdim.2; omega⟩
  obtain ⟨l,hlr,hlu,hll⟩ := window_rank hκ' hn'
  obtain ⟨P,p,hP,hv,hp0,hp',hb,hwv⟩ := hin
  rw [← hP, ← hw']
  refine miss_bound (A t) hf hj hS hst ?_
  intro z hz T hT
  obtain ⟨hflat,hxx,hy,hy',hblock⟩ := hreg t z hz
  have hmt := hsize.1
  obtain ⟨hz₁,hz₂⟩ := window_gap (F := ‖T‖) hbig' (Nat.cast_pos.mpr hmt)
    hsize.2.2.2.2.1 hη hη' ha
  exact crossing_window (fun i => (z i).1) (fun i => (z i).2) T hT hmt hlr hlu
    hϑ hϑ' ha ha' hη hη' hH hH' hflat hxx hy hy' hz₁ hz₂ rfl hv hq rfl
    (lt_min (by have := hdim.1; omega) (by have := hdim.2; omega))
    hc hρ hκ hc' hll hblock hp0 hp' hb hwv J

end CausalEraseGatesRaiseLinearAttentionRecall
