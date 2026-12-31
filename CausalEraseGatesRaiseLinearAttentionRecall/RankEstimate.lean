/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Readout
public import CausalEraseGatesRaiseLinearAttentionRecall.Means
public import CausalEraseGatesRaiseLinearAttentionRecall.RawConcentration

/-!
# Spherical rank-one matrices in the operator norm
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {r d : ℕ}

theorem projector_nonneg (k : Direction d) :
    0 ≤ vecMulVec k.val k.val := by
  simpa using (posSemidef_vecMulVec_self_star (k.val : Fin d → ℝ)).nonneg

/-- Rank-one norm control for both the main phase and the later writes. -/
theorem rank_norm (v : Direction r) (k : Direction d) :
    ‖vecMulVec v.val k.val‖ ≤ 1 := by
  have h (u : Direction r) :=
    l2_opNorm_conjTranspose_mul_self (vecMulVec u.val k.val)
  have g := l2_opNorm_conjTranspose_mul_self (vecMulVec k.val k.val)
  specialize h v
  simp only [conjTranspose_eq_transpose_of_trivial,transpose_vecMulVec,
    vecMulVec_mul_vecMulVec,unit_dot,one_smul] at h g
  by_contra! hx
  have hw := mul_lt_mul_of_pos_left hx (zero_lt_one.trans hx)
  rw [mul_one] at hw
  have hy := hx.trans hw
  rw [← h] at hy
  exact (mul_lt_mul_of_pos_left hy (zero_lt_one.trans hy)).ne (by rw [mul_one]; exact g)

theorem rank_continuous :
    Continuous (fun z : Direction d × Direction r => vecMulVec z.2.val z.1.val) := by
  apply continuous_matrix
  intro i j
  simp only [vecMulVec_apply]
  fun_prop

/-- Move a coordinate calculation into a matrix-valued integral. -/
theorem matrix_entry {α : Type} [MeasurableSpace α] {μ : Measure α}
    {X : α → Matrix (Fin r) (Fin d) ℝ} (hi : Integrable X μ) (i : Fin r) (j : Fin d) :
    (∫ x, X x ∂μ) i j = ∫ x, X x i j ∂μ := by
  let L : Matrix (Fin r) (Fin d) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun A => A i j
      map_add' := by intro _ _; rfl
      map_smul' := by intro _ _; rfl }
  exact (L.toContinuousLinearMap.integral_comp_comm hi).symm

theorem projector_mean (d : ℕ) [NeZero d] :
    (∫ k : Direction d, vecMulVec k.val k.val ∂spherical d) =
      (1/(d:ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  let _ := spherical_probability d
  have hc : Continuous (fun k : Direction d => vecMulVec k.val k.val) :=
    rank_continuous.comp (continuous_id.prodMk continuous_id)
  have hi := hc.integrable_of_hasCompactSupport (μ := spherical d)
    (HasCompactSupport.of_compactSpace _)
  ext i j
  rw [matrix_entry hi]
  simp [vecMulVec_apply,coord_cov,one_apply,mul_ite]
end CausalEraseGatesRaiseLinearAttentionRecall
