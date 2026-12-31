/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.DilationNorm

/-!
# Order bound for the square of the symmetric dilation
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Combines the two variance bounds in a single PSD comparison for the dilation. -/
theorem blocks_le_scalar {A : Matrix m m ℝ} {B : Matrix n n ℝ} {c : ℝ}
    (ha : A ≤ c • (1 : Matrix m m ℝ)) (hb : B ≤ c • (1 : Matrix n n ℝ)) :
    fromBlocks A 0 0 B ≤ c • (1 : Matrix (m ⊕ n) (m ⊕ n) ℝ) := by
  let U : Matrix (m ⊕ n) m ℝ := fromRows 1 0
  let V : Matrix (m ⊕ n) n ℝ := fromRows 0 1
  have h := add_nonneg ((sub_nonneg.mpr ha).posSemidef.mul_mul_conjTranspose_same U).nonneg
    ((sub_nonneg.mpr hb).posSemidef.mul_mul_conjTranspose_same V).nonneg
  apply sub_nonneg.mp
  rw [← fromBlocks_one,fromBlocks_smul,sub_eq_add_neg,fromBlocks_neg,fromBlocks_add]
  dsimp [U,V] at h
  simp only [conjTranspose_eq_transpose_of_trivial,transpose_fromRows] at h
  rw [fromRows_mul,fromRows_mul_fromCols,fromRows_mul,fromRows_mul_fromCols,fromBlocks_add] at h
  simpa [sub_eq_add_neg] using h
end CausalEraseGatesRaiseLinearAttentionRecall
