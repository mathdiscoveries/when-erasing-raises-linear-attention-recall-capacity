/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.MainOperator
public import CausalEraseGatesRaiseLinearAttentionRecall.Centered

/-!
# Gram matrix bounds for independent readouts
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
variable {r d p : ℕ}

theorem op_energy (B : Matrix (Fin r) (Fin d) ℝ) (x : Fin d → ℝ) :
    ∑ i, (B *ᵥ x) i ^ 2 ≤ ‖B‖^2 * ∑ j, x j ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_mulVec B
    ((EuclideanSpace.equiv (Fin d) ℝ).symm x)) 2
  simpa [mul_pow,PiLp.norm_sq_eq_of_L2] using h

/-- Sum the operator bound over the columns, as needed for the quadratic form in H2. -/
theorem op_trace (B : Matrix (Fin r) (Fin d) ℝ) (C : Matrix (Fin d) (Fin p) ℝ) :
    ((B*C)ᵀ * (B*C)).trace ≤ ‖B‖^2 * (Cᵀ*C).trace := by
  simp only [trace,diag_apply,transpose_apply,Matrix.mul_apply,← sq]
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => op_energy B (fun k => C k j)

theorem gram_bound (B : Matrix (Fin r) (Fin d) ℝ) :
    √(((Bᵀ*B)ᵀ*(Bᵀ*B)).trace) ≤ ‖B‖ * √((Bᵀ*B).trace) := by
  have h := op_trace Bᵀ B
  rw [transpose_norm] at h
  exact (Real.sqrt_le_sqrt h).trans (by
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)])

theorem image_deviation [NeZero d] (B : Matrix (Fin r) (Fin d) ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (spherical d).real {x | s * (‖B‖ * √((Bᵀ*B).trace)) / d <
      |(∑ i, (B *ᵥ x.val) i ^ 2) - (Bᵀ*B).trace / d|} ≤ 4 * exp (-s/4) := by
  let _ := spherical_probability d
  have h := centered_tail (Bᵀ*B) (by rw [transpose_mul,transpose_transpose]) s
  simp only [← mulVec_mulVec,dotProduct_transpose_mulVec] at h
  simp only [dotProduct,← sq] at h
  refine (measureReal_mono ?_).trans h
  intro x hx
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (gram_bound B) hs) (by positivity)) hx
end CausalEraseGatesRaiseLinearAttentionRecall
