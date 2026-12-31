/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.CrossingRates

/-!
# Uniform cap and intersection inputs to the window estimate
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

theorem crossing_inputs
    {r d m w : ℕ → ℕ} {B L : ℕ → ℝ} {δ k η σ ϑ : ℝ} {q : ℕ}
    (hr : Tendsto r atTop atTop)
    (hdm : Tendsto (fun i => (d i:ℝ)/m i) atTop (𝓝 0))
    (hQ : Tendsto (fun i => (r i:ℝ)*d i/m i) atTop atTop)
    (hl : Tendsto L atTop atTop)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hk : 0 < k) (hk' : k ≤ 1)
    (hη : 0 < η) (hη' : η ≤ δ/100) (hσ : σ = k*δ/100)
    (hϑ : 0 < ϑ) (hq : 0 < q) (hϑ' : ϑ ≤ 1)
    (ha : ∀ᶠ i in atTop, 0 < m i ∧ 0 < w i ∧ k*L i ≤ B i ∧
      (r i:ℝ)*d i/m i ≤ 3*L i ∧ (1+δ/3)*((r i:ℝ)*d i/m i) ≤ 2*L i+B i ∧
      (1/2-δ/16)*B i-σ*L i ≤ Real.log (w i) ∧ L i-σ*L i ≤ Real.log (m i)) :
    ∀ᶠ i in atTop, ∃ P p : ℝ,
      Real.exp (-(w i:ℝ)*P) = Real.exp (-Real.exp (σ*L i)) ∧
      (∀ v : Direction (r i), 2*P ≤ (spherical (r i)).real
        {x | √(45*(k/1000)*d i/m i) ≤ ⟪v.val,x.val⟫_ℝ}) ∧
      0 < p ∧ 2*P*((4*q:ℕ):ℝ) ≤ ϑ*m i*p ∧
      2*P*Real.exp (-((r i:ℝ)*√((1+6*η)*d i/m i)^2/(1+k/20))) ≤ p^2 ∧
      ∀ u : Direction (r i), 4*p ≤ (spherical (r i)).real
        {x | √((1+6*η)*d i/m i) ≤ ⟪u.val,x.val⟫_ℝ} := by
  have hs : 0 < σ := by rw [hσ]; positivity
  have hf := (Real.tendsto_exp_atTop.comp (hl.const_mul_atTop hs)).const_mul_atTop hϑ
  filter_upwards [hl.eventually_ge_atTop 0,ha,hf.eventually_ge_atTop (32*q),
    scaled_cap hr hdm hQ (by positivity : 0 < 45*(k/1000)) hs,
    scaled_cap hr hdm hQ (by positivity : 0 < 1+6*η) hs] with i hL hv hF h₁ h₂
  obtain ⟨hm,hw,hB,hX,hcut,hD,hM⟩ := hv
  obtain ⟨hu,hp,hp'⟩ := crossing_rates hL hB (by positivity) hX hcut hD hM
    hδ hδ' hk hk' hη hη' hσ hϑ hq hϑ' hF
  rw [Real.exp_log (by positivity)] at hp
  refine ⟨_,_,?_,fun v => hu.trans (h₁ v),by positivity,hp,?_,?_⟩
  · rw [Real.exp_sub,Real.exp_log (by positivity),neg_mul,mul_div_cancel₀ _ (by positivity)]
  · rw [Real.sq_sqrt (by positivity),
      show (r i:ℝ)*((1+6*η)*d i/m i) = (1+6*η)*((r i:ℝ)*d i/m i) by ring]
    exact hp'
  intro u
  rw [mul_div_cancel₀ _ (by norm_num)]
  exact h₂ u

end CausalEraseGatesRaiseLinearAttentionRecall
