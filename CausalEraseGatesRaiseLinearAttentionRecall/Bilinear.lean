/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.PSDTail

/-!
# Bounds for rectangular matrices on independent spherical arguments
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
open scoped InnerProductSpace RealInnerProductSpace
variable {r d : ℕ} [NeZero r] [NeZero d]

omit [NeZero r] in
/-- The positive-form estimate applies directly to squared image lengths. -/
theorem image_tail (B : Matrix (Fin r) (Fin d) ℝ) (s : ℝ) :
    (spherical d).real {k | s*(Bᵀ*B).trace < (d:ℝ)*((B *ᵥ k.val) ⬝ᵥ (B *ᵥ k.val))} ≤
      √2 * Real.exp (-s/4) := by
  have hp : (Bᵀ * B).PosSemidef := by simpa using Matrix.posSemidef_conjTranspose_mul_self B
  simpa only [← mulVec_mulVec,dotProduct_transpose_mulVec] using psd_tail hp s

/-- Integrate the conditional linear transform by the trace-one quadratic estimate. -/
theorem bilinear_mgf (B : Matrix (Fin r) (Fin d) ℝ) (ht : (Bᵀ*B).trace = 1) :
    (∫ z : Direction d × Direction r,
      Real.exp (√((r:ℝ)*d/2)*(z.2.val ⬝ᵥ (B *ᵥ z.1.val)))
      ∂(spherical d).prod (spherical r)) ≤ √2 := by
  let _ := spherical_probability r
  let _ := spherical_probability d
  let f (z : Direction d × Direction r) :=
    Real.exp (√((r:ℝ)*d/2)*(z.2.val ⬝ᵥ (B *ᵥ z.1.val)))
  have hf : Integrable f ((spherical d).prod (spherical r)) :=
    (show Continuous f by simp only [f,mulVec,dotProduct]; fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hp : (Bᵀ * B).PosSemidef := by simpa using Matrix.posSemidef_conjTranspose_mul_self B
  have hm := psd_mgf hp ht (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
  rw [show (1:ℝ)-2*(1/4) = 2⁻¹ by norm_num,Real.sqrt_inv,one_div (√2)⁻¹,inv_inv] at hm
  rw [integral_prod f hf]
  refine le_trans (integral_mono hf.integral_prod_left
    (sphere_integrable (by simp only [mulVec,dotProduct]; fun_prop)) ?_) hm
  intro k
  let y : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (B *ᵥ k.val)
  have he (v : Direction r) : f (k,v) =
      Real.exp (√((r:ℝ)*d/2)*⟪y,v.val⟫_ℝ) := by
    rw [← dot_real_inner,dotProduct_comm]
  simp only [he,← mulVec_mulVec,dotProduct_transpose_mulVec]
  refine (linear_mgf y _).trans (Real.exp_le_exp.mpr (le_of_eq ?_))
  have hr : (r:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne r
  rw [mul_pow,Real.sq_sqrt (by positivity),← real_inner_self_eq_norm_sq,← dot_real_inner]
  change (r:ℝ)*d/2*(y ⬝ᵥ y)/(2*r) = 1/4*d*(y ⬝ᵥ y)
  field_simp
  ring

end CausalEraseGatesRaiseLinearAttentionRecall
