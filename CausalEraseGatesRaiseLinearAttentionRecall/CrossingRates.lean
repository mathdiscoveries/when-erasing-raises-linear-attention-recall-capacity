/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.CrossingExponent

/-!
# From logarithmic slack to finite probability bounds
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real



theorem crossing_rates
    {L B X D M δ k η σ : ℝ}
    (hL : 0 ≤ L) (hB : k*L ≤ B)
    (hX : 0 ≤ X) (hX' : X ≤ 3*L)
    (hcut : (1+δ/3)*X ≤ 2*L+B)
    (hD : (1/2-δ/16)*B-σ*L ≤ D) (hM : L-σ*L ≤ M)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hk : 0 < k) (hk' : k ≤ 1)
    (hη : 0 < η) (hη' : η ≤ δ/100) (hσ : σ = k*δ/100)
    {ϑ : ℝ} {q : ℕ} (hϑ : 0 < ϑ) (hq : 0 < q) (hϑ' : ϑ ≤ 1)
    (hfactor : 32*q ≤ ϑ*Real.exp (σ*L)) :
    let P := Real.exp (σ*L-D)
    let p := Real.exp (-((1+σ)*(1+6*η)*X/2))/4
    2*P ≤ Real.exp (-((1+σ)*(45*(k/1000))*X/2)) ∧
    2*P*((4*q:ℕ):ℝ) ≤ ϑ*Real.exp M*p ∧
    2*P*Real.exp (-((1+6*η)*X/(1+k/20))) ≤ p^2 := by
  obtain ⟨h₁,h₂,h₃⟩ := crossing_exponents hL hB hX hX' hcut hD hM hδ hδ' hk hk' hη hη' hσ
  have hf : 32 ≤ Real.exp (σ*L) := by
    have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
    exact le_trans (by linarith : 32 ≤ 32*(q:ℝ))
      (hfactor.trans (mul_le_of_le_one_left (Real.exp_pos _).le hϑ'))
  have ha : 32*Real.exp (σ*L-D) ≤ Real.exp (2*σ*L-D) := by
    refine (mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  dsimp only
  refine ⟨by linarith [Real.exp_le_exp.mpr h₁,Real.exp_pos (σ*L-D)],?_,?_⟩
  · have hb := mul_le_mul_of_nonneg_right hfactor (Real.exp_pos (σ*L-D)).le
    rw [mul_assoc ϑ,← Real.exp_add,show σ*L+(σ*L-D) = 2*σ*L-D by ring] at hb
    have hc := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₂) hϑ.le
    rw [sub_eq_add_neg M,Real.exp_add] at hc
    push_cast
    linarith
  have hh := mul_le_mul_of_nonneg_right (ha.trans (Real.exp_le_exp.mpr h₃))
    (Real.exp_pos (-((1+6*η)*X/(1+k/20)))).le
  have he : Real.exp ((1+6*η)*X/(1+k/20)-(1+σ)*(1+6*η)*X) *
      Real.exp (-((1+6*η)*X/(1+k/20))) = Real.exp (-((1+σ)*(1+6*η)*X/2))^2 := by
    rw [sq,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  rw [he] at hh
  linarith

end CausalEraseGatesRaiseLinearAttentionRecall
