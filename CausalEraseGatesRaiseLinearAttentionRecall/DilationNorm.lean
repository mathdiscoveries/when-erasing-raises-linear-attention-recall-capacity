/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.TraceIntegral
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Operator norm bounds for a symmetric dilation
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  [Nonempty m] [Nonempty n]

omit [Nonempty m] [DecidableEq m] in
theorem column_norm {U : Matrix m n ℝ} (hu : Uᵀ * U = 1) : ‖U‖ = 1 := by
  have he := l2_opNorm_conjTranspose_mul_self U
  rw [conjTranspose_eq_transpose_of_trivial,hu,norm_one] at he
  nlinarith [norm_nonneg U]

theorem dilation_norm (X : Matrix m n ℝ) :
    ‖X‖ ≤ ‖fromBlocks 0 X Xᵀ 0‖ ∧ ‖fromBlocks 0 X Xᵀ 0‖ ≤ 2 * ‖X‖ := by
  let U : Matrix (m ⊕ n) m ℝ := fromRows 1 0
  let V : Matrix (m ⊕ n) n ℝ := fromRows 0 1
  have hu : ‖U‖ = 1 := column_norm (by simp [U,transpose_fromRows,fromCols_mul_fromRows])
  have hv : ‖V‖ = 1 := column_norm (by simp [V,transpose_fromRows,fromCols_mul_fromRows])
  have hut : ‖Uᵀ‖ = 1 := by rw [← conjTranspose_eq_transpose_of_trivial,
    l2_opNorm_conjTranspose,hu]
  have hvt : ‖Vᵀ‖ = 1 := by rw [← conjTranspose_eq_transpose_of_trivial,
    l2_opNorm_conjTranspose,hv]
  let D := fromBlocks 0 X Xᵀ 0
  constructor
  · have he : Uᵀ * D * V = X := by
      dsimp [U,D,V]
      rw [transpose_fromRows,fromCols_mul_fromBlocks,fromCols_mul_fromRows]
      simp
    calc
      _ = ‖Uᵀ * D * V‖ := congrArg _ he.symm
      _ ≤ ‖Uᵀ * D‖ * ‖V‖ := l2_opNorm_mul _ _
      _ ≤ ‖D‖ := by rw [hv,mul_one]; simpa [hut] using l2_opNorm_mul Uᵀ D
  · have he : D = U * X * Vᵀ + V * Xᵀ * Uᵀ := by
      dsimp [U,D,V]
      rw [transpose_fromRows,transpose_fromRows,fromRows_mul,fromRows_mul_fromCols,
        fromRows_mul,fromRows_mul_fromCols,fromBlocks_add]
      simp
    rw [show fromBlocks 0 X Xᵀ 0 = D from rfl,he,two_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (l2_opNorm_mul _ _).trans ?_
      rw [hvt,mul_one]
      simpa [hu] using l2_opNorm_mul U X
    · refine (l2_opNorm_mul _ _).trans ?_
      rw [hut,mul_one,← conjTranspose_eq_transpose_of_trivial]
      simpa only [hv,l2_opNorm_conjTranspose,one_mul] using l2_opNorm_mul V Xᴴ
end CausalEraseGatesRaiseLinearAttentionRecall
