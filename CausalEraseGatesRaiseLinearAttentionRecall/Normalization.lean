/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Contraction
public import Mathlib.Analysis.Matrix.Order

/-!
# Reducing rectangular product estimates to a square test matrix
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix
open scoped MatrixOrder
variable {r d : ℕ}

/-- The row specialization in the normalization argument of (3.12). -/
theorem row_energy (x : Fin d → ℝ) (P : Matrix (Fin d) (Fin d) ℝ) :
    let M := replicateRow (Fin 1) x
    ((M*P)ᵀ*(M*P)).trace = dotProduct (x ᵥ* P) (x ᵥ* P) := by
  intro M
  have he : M*P = replicateRow (Fin 1) (x ᵥ* P) := by
    ext i j
    rfl
  rw [he]
  simp [trace, mul_apply, dotProduct]

/-- After conditioning on a nonzero test matrix, any square Gram factor suffices. -/
theorem gram_reduction {M : Matrix (Fin r) (Fin d) ℝ} (hne : M ≠ 0) :
    ∃ B : Matrix (Fin d) (Fin d) ℝ, (Bᵀ*B).trace = 1 ∧
      ∀ (p : ℕ) (Z : Matrix (Fin d) (Fin p) ℝ),
      ((M*Z)ᵀ*(M*Z)).trace = (Mᵀ*M).trace * ((B*Z)ᵀ*(B*Z)).trace := by
  have hp : (Mᵀ*M).PosSemidef := by simpa using posSemidef_conjTranspose_mul_self M
  have ht : 0 < (Mᵀ*M).trace := by
    refine lt_of_le_of_ne hp.trace_nonneg fun h => hne ?_
    exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (by simpa using h.symm)
  obtain ⟨A,hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.nonneg
  have he : Aᵀ*A = Mᵀ*M := by simpa [star_eq_conjTranspose] using hA.symm
  let c := (Mᵀ*M).trace
  let B := (√c)⁻¹ • A
  have hb : Bᵀ * B = c⁻¹ • (Mᵀ*M) := by
    unfold B
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_inv,
      Real.mul_self_sqrt ht.le, he]
  refine ⟨B,?_,?_⟩
  · rw [hb,trace_smul,smul_eq_mul,inv_mul_cancel₀ ht.ne']
  · intro p Z
    rw [transpose_mul,transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Bᵀ,
      hb, Matrix.smul_mul,Matrix.mul_smul,trace_smul,smul_eq_mul,
      mul_inv_cancel_left₀ ht.ne', Matrix.mul_assoc]

end CausalEraseGatesRaiseLinearAttentionRecall
