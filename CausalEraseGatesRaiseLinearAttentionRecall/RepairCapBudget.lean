/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.MainBudget

/-!
# Common cap exponents for the main phase and all repair epochs
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


variable {m d r L u δ R c D : ℝ}

set_option maxHeartbeats 1000000 in
/-- Numerical margins in (3.2), including the extra allowance for sums
of up to D old columns. R denotes the sum of the two logarithms. -/
theorem repair_cap_budget (hδ : δ ∈ Set.Ioc (0:ℝ) (1/2)) (hL : 0 < L)
    (hR : L ≤ R) (hd : 0 < d) (hr : 0 < r) (hm : 0 < m)
    (hm' : 2*m*R ≤ (1-δ)*r*d) (hc : 0 ≤ c) (hc' : c ≤ (δ/100)^2/2)
    (hD : 20 ≤ D*δ) (hD' : 0 < D) :
    let t := δ/100
    let W := (1+t)*m
    let C := W/d
    let g := (1+δ/2)*R
    let T := √(4.4*L/d)
    0 < 1-11*t ∧ 0 ≤ g ∧ 10*L ≤ D*(g-L) ∧
    2*W*g ≤ r*d*(1-11*t)^2 ∧
    2*((1+2*t)*m/d)*g ≤ r*(1-10*t)^2 ∧
    2*C*(c*L) ≤ r*t^2 ∧
    0 < T ∧ 40*(2.2*L/20) ≤ d*T^2 ∧ T*√(W/r) ≤ 1.5 ∧
    2*C*(2.2*L) ≤ r*1.5^2 := by
  obtain ⟨hδ,hδ'⟩ := hδ
  have h₀ : 0 ≤ R := by linarith
  have ht : 0 < 1-11*(δ/100) := by linarith
  have he : (1+2*(δ/100))*(1+δ/2)*(1-δ) ≤ (1-11*(δ/100))^2 := by
    linarith [sq_nonneg δ,show 0 ≤ δ^3 by positivity]
  have h₁ : 2*((1+2*(δ/100))*m)*((1+δ/2)*R) ≤ r*d*(1-11*(δ/100))^2 := by
    linarith [mul_le_mul_of_nonneg_right hm'
      (show 0 ≤ (1+2*(δ/100))*(1+δ/2) by positivity),
      mul_le_mul_of_nonneg_right he (show 0 ≤ r*d by positivity)]
  have h₂ : 2*m*L ≤ r*d := by
    linarith [mul_le_mul_of_nonneg_left hR hm.le,show 0 ≤ δ*r*d by positivity]
  have h₃ : 2*((1+δ/100)*m)*L ≤ (1+δ/100)*r*d := by
    linarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 1+δ/100 by positivity)]
  have h₄ : 4.4*L*((1+δ/100)*m) ≤ 1.5^2*(d*r) := by
    linarith [mul_le_mul_of_nonneg_right hδ' (show 0 ≤ r*d by positivity),
      show 0 ≤ r*d by positivity]
  have h₅ : 0 ≤ 4.4*L/d := by positivity
  dsimp only
  refine ⟨ht,by positivity,?_,?_,?_,?_,by positivity,?_,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_right hD hL.le,
      mul_le_mul_of_nonneg_left hR (show 0 ≤ D*(1+δ/2) by positivity)]
  · refine le_trans ?_ h₁
    gcongr
    linarith
  · rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ hd]
    refine h₁.trans ?_
    rw [mul_right_comm r d]
    gcongr
    linarith
  · rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ hd]
    have h₆ : 2*((1+δ/100)*m)*L ≤ 2*r*d := by
      refine h₃.trans ?_
      gcongr; linarith
    linarith [mul_le_mul_of_nonneg_right hc'
      (show 0 ≤ 2*((1+δ/100)*m)*L by positivity),
      mul_le_mul_of_nonneg_right h₆ (sq_nonneg (δ/100))]
  · rw [sq_sqrt h₅,mul_div_cancel₀ _ hd.ne']; linarith
  · apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,sq_sqrt h₅,sq_sqrt (by positivity),div_mul_div_comm,div_le_iff₀ (by positivity)]
    exact h₄
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ hd]
  linarith

theorem repair_slack_budget (hu : 1 ≤ u) (ht : exp (-u) ≤ δ/100)
    (hm : 0 < m) (hm' : L-u ≤ log m) (hd : 0 < d) (he : L = log r+log d)
    (hD : 0 < D) (hD' : log D ≤ u) :
    let t := δ/100
    m + exp (L-2000000*u) ≤ (1+t)*m ∧
    1-11*t + 2*exp (-20000*u) ≤ 1-10*t ∧
    (1+t)*m/d + D*exp (log r-50*u) ≤ (1+2*t)*m/d := by
  have h₁ : exp (L-2000000*u) ≤ exp (-u)*m := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) hm.ne',log_exp,log_exp]; linarith
  have h₂ : 2*exp (-20000*u) ≤ exp (-u) := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_exp,log_exp]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₃ : D*exp (log r-50*u)*d ≤ exp (-u)*m := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    simp (disch := positivity) only [log_mul,log_exp]; linarith
  have h₄ := mul_le_mul_of_nonneg_right ht hm.le
  dsimp only
  refine ⟨by linarith,by linarith,?_⟩
  apply le_of_mul_le_mul_right _ hd
  rw [add_mul,div_mul_cancel₀ _ hd.ne',div_mul_cancel₀ _ hd.ne']
  linarith
end CausalEraseGatesRaiseLinearAttentionRecall
