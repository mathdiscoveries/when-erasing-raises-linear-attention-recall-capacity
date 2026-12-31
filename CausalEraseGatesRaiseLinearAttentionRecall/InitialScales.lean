/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.LateRegular

/-!
# One envelope for old and late readouts at the start of the window
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


variable {r d m L C A F U θ : ℝ}

theorem late_scales
    (hr : 0 < r) (hd : 0 < d) (hL : 1 ≤ L) (_hF : 0 ≤ F)
    (ha : d*A^2 = 40*L) (hu : 0 ≤ U) (he : r*d*U^2 = C^2*L^2*F^2)
    (hC : 10000 ≤ C^2) {x : ℝ} (hx : r*x ≤ 50*L*F^2) (hx' : 0 ≤ x) :
    200*x ≤ d*U^2 ∧ A*√x ≤ U := by
  have hl : 0 < L := by linarith
  have hh : 10000*L^2*F^2 ≤ r*d*U^2 := by
    rw [he]
    gcongr
  constructor
  · apply le_of_mul_le_mul_left _ hr
    linarith only [hh,hx,mul_le_mul_of_nonneg_right (show L ≤ L^2 by nlinarith) (sq_nonneg F)]
  apply le_of_sq_le_sq _ hu
  rw [mul_pow,Real.sq_sqrt hx']
  apply le_of_mul_le_mul_left _ (mul_pos hr hd)
  calc
    _ = d*A^2*(r*x) := by ring
    _ ≤ 40*L*(50*L*F^2) := by rw [ha]; gcongr
    _ ≤ _ := by linarith only [hh,show 0 ≤ L^2*F^2 by positivity]

theorem old_scales
    (hr : 0 < r) (hd : 0 < d) (hL : 1 ≤ L) (_hF : 0 ≤ F)
    (ha : d*A^2 = 40*L) (hu : 0 ≤ U) (he : r*d*U^2 = C^2*L^2*F^2)
    (hθ : 0 < θ) (hC : 80 ≤ θ*C^2) (hm : 0 < m) (hm' : r*d/m ≤ 3*L)
    {x : ℝ} (hx : r*x ≤ 2*F^2/θ) (hx' : 0 ≤ x) :
    2/√θ*F/√m ≤ U ∧ A*√x ≤ U := by
  have hl : 0 < L := by linarith
  have hh : 80*L*F^2 ≤ θ*(r*d*U^2) := by
    rw [he,← mul_assoc,← mul_assoc]
    have hl' : L ≤ L^2 := by nlinarith
    gcongr
  constructor
  · apply le_of_sq_le_sq _ hu
    rw [div_pow,mul_pow,div_pow,Real.sq_sqrt hθ.le,Real.sq_sqrt hm.le]
    apply le_of_mul_le_mul_left _ (show 0 < θ*(r*d) by positivity)
    calc
      _ = 4*F^2*(r*d/m) := by field_simp; ring
      _ ≤ 4*F^2*(3*L) := by gcongr
      _ ≤ _ := by linarith only [hh,show 0 ≤ L*F^2 by positivity]
  apply le_of_sq_le_sq _ hu
  rw [mul_pow,Real.sq_sqrt hx']
  apply le_of_mul_le_mul_left _ (show 0 < θ*(r*d) by positivity)
  calc
    _ = d*A^2*(r*x*θ) := by ring
    _ ≤ 40*L*(2*F^2) := by
      rw [ha]
      exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hθ).mp hx) (by positivity)
    _ ≤ _ := by linarith only [hh]

end CausalEraseGatesRaiseLinearAttentionRecall
