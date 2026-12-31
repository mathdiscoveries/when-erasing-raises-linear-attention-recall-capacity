/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.TraceSum

/-!
# Exponential bound for the centered quadratic form with unit Frobenius norm
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
variable {q : ℕ} [NeZero q]

/-- Pair two tangent inequalities with the zero-mean term from integration by parts. -/
theorem tilt_tangent (X Y Z : ℝ) (hZ : 0 ≤ Z) :
    2*Real.exp (X/4) ≤ 1 + Real.exp (Y/4) +
      (1/4) * ((2*X+Z-Y)*Real.exp (X/4)) := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (Y/4-X/4)) (Real.exp_pos (X/4)).le
  have h' := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(X/4))) (Real.exp_pos (X/4)).le
  rw [← Real.exp_add,sub_add_cancel] at h
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h'
  linarith [mul_nonneg hZ (Real.exp_pos (X/4)).le]

theorem centered_mgf (B : Matrix (Fin q) (Fin q) ℝ) (hB : Bᵀ = B)
    (ht : (Bᵀ * B).trace = 1) :
    (∫ x : Direction q, Real.exp (((q:ℝ)*(x.val ⬝ᵥ (B *ᵥ x.val)) - B.trace)/4)
      ∂spherical q) ≤ 2 := by
  let _ := spherical_probability q
  let X (x : Direction q) := (q:ℝ)*(x.val ⬝ᵥ (B *ᵥ x.val)) - B.trace
  let Y (x : Direction q) := (1/4:ℝ)*q*(x.val ⬝ᵥ ((Bᵀ * B) *ᵥ x.val))
  let D (x : Direction q) := (2*X x +
      q*((x.val ⬝ᵥ (B *ᵥ x.val))^2 - (B *ᵥ x.val) ⬝ᵥ (B *ᵥ x.val))) * Real.exp (X x/4)
  have hc : Continuous X := by simp only [X,mulVec,dotProduct]; fun_prop
  have hy : Continuous Y := by simp only [Y,mulVec,dotProduct]; fun_prop
  have hd : Continuous D := by simp only [D,mulVec,dotProduct]; fun_prop
  have hz : (∫ x, D x ∂spherical q) = 0 := tilted_trace B hB
  have hh : (∫ x, 2 * Real.exp (X x/4) ∂spherical q) ≤
      ∫ x, 1 + Real.exp (Y x) + (1/4) * D x ∂spherical q := by
    apply integral_mono (sphere_integrable (by fun_prop)) (sphere_integrable (by fun_prop))
    intro x
    dsimp only [Y,D]
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    convert tilt_tangent (X x) ((q:ℝ)*((B *ᵥ x.val) ⬝ᵥ (B *ᵥ x.val)))
      ((q:ℝ)*(x.val ⬝ᵥ (B *ᵥ x.val))^2) (by positivity) using 1
    ring_nf
  rw [integral_const_mul,integral_add (sphere_integrable (by fun_prop))
    (sphere_integrable (by fun_prop)),integral_const_mul,hz,integral_add (integrable_const _)
      (sphere_integrable (by fun_prop)),integral_const] at hh
  simp only [probReal_univ,one_smul,mul_zero,add_zero] at hh
  have hp : (Bᵀ * B).PosSemidef := by
    simpa using Matrix.posSemidef_conjTranspose_mul_self B
  have hm : (∫ x, Real.exp (Y x) ∂spherical q) ≤ 1 / √(1-2*(1/4)) :=
    psd_mgf hp ht (by norm_num) (by norm_num)
  rw [show (1:ℝ)-2*(1/4) = 2⁻¹ by norm_num,Real.sqrt_inv,one_div,inv_inv] at hm
  change (∫ x, Real.exp (X x/4) ∂spherical q) ≤ 2
  linarith [show √2 ≤ (2:ℝ) by norm_num [Real.sqrt_le_iff]]

end CausalEraseGatesRaiseLinearAttentionRecall
