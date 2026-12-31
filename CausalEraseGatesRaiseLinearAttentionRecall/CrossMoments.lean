/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.RankMean
public import CausalEraseGatesRaiseLinearAttentionRecall.BilinearTail

/-!
# First and second moments for the main phase
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
variable {r d : ℕ}

/-- Trace pairing used to test the matrix means against the previous state. -/
theorem pair_rank (B : Matrix (Fin r) (Fin d) ℝ) (z : Direction d × Direction r) :
    ((vecMulVec z.2.val z.1.val)ᵀ * B).trace = z.2.val ⬝ᵥ (B *ᵥ z.1.val) := by
  rw [transpose_vecMulVec,vecMulVec_mul,trace_vecMulVec,dotProduct_comm,dotProduct_mulVec]

theorem frobenius_step (B : Matrix (Fin r) (Fin d) ℝ) (z : Direction d × Direction r) :
    let W := vecMulVec z.2.val z.1.val
    ((B+W)ᵀ*(B+W)).trace =
      (Bᵀ*B).trace + 2 * (z.2.val ⬝ᵥ (B *ᵥ z.1.val)) + 1 := by
  intro W
  have h : (Bᵀ*W).trace = (Wᵀ*B).trace := by
    rw [← trace_transpose (Bᵀ*W),transpose_mul,transpose_transpose]
  have he : (Wᵀ*W).trace = 1 := by
    unfold W
    rw [transpose_vecMulVec,
      vecMulVec_mul_vecMulVec,unit_dot,one_smul,trace_vecMulVec,unit_dot]
  rw [transpose_add,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,
    trace_add,trace_add,trace_add,h,he,show (Wᵀ*B).trace = _ from pair_rank B z]
  ring

/-- Moments of the cross term for H1, with the factor two included. -/
theorem cross_moments [NeZero r] [NeZero d] (B : Matrix (Fin r) (Fin d) ℝ) :
    let μ := (spherical d).prod (spherical r)
    let Y (z : Direction d × Direction r) := 2 * (z.2.val ⬝ᵥ (B *ᵥ z.1.val))
    (∫ z, Y z ∂μ) = 0 ∧ (∫ z, ‖Y z‖^2 ∂μ) = 4*(Bᵀ*B).trace / ((r:ℝ)*d) := by
  intro μ Y
  let _ := spherical_probability r
  let _ := spherical_probability d
  let w (z : Direction d × Direction r) := z.2.val ⬝ᵥ (B *ᵥ z.1.val)
  let W (z : Direction d × Direction r) := vecMulVec z.2.val z.1.val
  let L : Matrix (Fin r) (Fin d) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun U => (Uᵀ*B).trace
      map_add' := by intro U V; rw [transpose_add,Matrix.add_mul,trace_add]
      map_smul' := by intro a U; simp [Matrix.smul_mul] }
  have hw (z) : L.toContinuousLinearMap (W z) = w z := pair_rank B z
  have hc : Continuous w := by simp only [w,dotProduct,mulVec]; fun_prop
  have hy : Continuous W := rank_continuous
  have hi : Integrable W μ := hy.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun z => w z • W z) μ :=
    (hc.smul hy).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : (∫ z, w z • W z ∂μ) = ((r:ℝ)*(d:ℝ))⁻¹ • B := by
    ext i j
    rw [matrix_entry hj]
    simp only [Matrix.smul_apply,smul_eq_mul,W,vecMulVec_apply,w,← mul_assoc,μ]
    rw [write_mean,div_eq_mul_inv,mul_comm]
  constructor
  · have h0 : (∫ z, W z ∂μ) = 0 := rank_mean r d
    change (∫ z, 2 * w z ∂μ) = 0
    simp_rw [integral_const_mul,← hw,L.toContinuousLinearMap.integral_comp_comm hi,h0,map_zero,mul_zero]
  · have heq (z) : ‖Y z‖^2 = 4 * L.toContinuousLinearMap (w z • W z) := by
      rw [map_smul,hw,smul_eq_mul,Real.norm_eq_abs,sq_abs]
      change (2 * w z)^2 = _
      ring
    simp_rw [heq,integral_const_mul,L.toContinuousLinearMap.integral_comp_comm hj,he,
      map_smul,smul_eq_mul]
    change 4 * (_ * (Bᵀ*B).trace) = _
    rw [div_eq_mul_inv]
    ring
end CausalEraseGatesRaiseLinearAttentionRecall
