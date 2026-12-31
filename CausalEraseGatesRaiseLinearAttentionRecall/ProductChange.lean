/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.OmitFactor
public import CausalEraseGatesRaiseLinearAttentionRecall.GramBound

/-!
# Effects of the erase product on memory and readout norms
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix
open scoped Matrix.Norms.L2Operator
variable {d r : ℕ} (S : Matrix (Fin r) (Fin d) ℝ) (P : Matrix (Fin d) (Fin d) ℝ)

/-- The subproduct bound also controls the Frobenius norm lost from
the old memory. -/
theorem product_frobenius_change :
    √(((S*P-S)ᵀ*(S*P-S)).trace) ≤ ‖P-1‖ * √((Sᵀ*S).trace) := by
  have h := op_trace (P-1)ᵀ Sᵀ
  rw [← transpose_mul,transpose_transpose,transpose_transpose,transpose_norm,
    trace_mul_comm S,trace_mul_comm,Matrix.mul_sub,Matrix.mul_one] at h
  refine (Real.sqrt_le_sqrt h).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]

/-- This estimate includes keys inside the batch and old queries. -/
theorem product_column_change (x : Direction d) :
    ‖(S*P).toEuclideanLin x.val - S.toEuclideanLin x.val‖ ≤ ‖S‖ * ‖P-1‖ := by
  have h := l2_opNorm_mulVec (S*(P-1)) x.val
  rw [mem_sphere_zero_iff_norm.mp x.property,mul_one] at h
  have ht := h.trans (l2_opNorm_mul S (P-1))
  change ‖(S*(P-1)).toEuclideanLin x.val‖ ≤ _ at ht
  rwa [Matrix.mul_sub,Matrix.mul_one,map_sub,LinearMap.sub_apply] at ht

theorem product_row_bound (h : ‖P‖ ≤ 1) (v : Direction r) :
    ‖((S*P)ᵀ).toEuclideanLin v.val‖ ≤ ‖(Sᵀ).toEuclideanLin v.val‖ := by
  rw [transpose_mul,euclidean_mul]
  exact (l2_opNorm_mulVec Pᵀ ((Sᵀ).toEuclideanLin v.val)).trans (mul_le_of_le_one_left (norm_nonneg _)
    ((transpose_norm _).trans_le h))
end CausalEraseGatesRaiseLinearAttentionRecall
