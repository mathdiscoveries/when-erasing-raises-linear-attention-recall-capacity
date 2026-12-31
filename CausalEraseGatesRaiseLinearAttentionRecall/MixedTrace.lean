/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Spectral

/-!
# Changing eigenbases in the trace exponential estimate
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix Unitary
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A B C U V : Matrix ι ι ℝ}

theorem scalar_exp_difference (x y z c : ℝ) :
    c * (exp x * z - z * exp y) ≤
      (c^2 + (x * z - z * y)^2) * (exp x + exp y) := by
  have h (a b : ℝ) : exp a - exp b ≤ (a - b) * exp a := by
    have e := mul_le_mul_of_nonneg_right (add_one_le_exp (b-a)) (exp_pos a).le
    rw [← exp_add,sub_add_cancel] at e
    linarith
  have h₁ : |exp x - exp y| ≤ |x-y| * (exp x + exp y) := by
    apply abs_sub_le_iff.mpr
    constructor
    · exact (h x y).trans (mul_le_mul (le_abs_self _) (le_add_of_nonneg_right
        (exp_pos _).le) (exp_pos _).le (abs_nonneg _))
    · exact (h y x).trans (mul_le_mul (by rw [abs_sub_comm]; exact le_abs_self _)
        (le_add_of_nonneg_left (exp_pos _).le) (exp_pos _).le (abs_nonneg _))
  calc
    _ ≤ |c*z*(exp x - exp y)| := by
      rw [show c * (exp x*z-z*exp y) = c*z*(exp x-exp y) by ring]
      exact le_abs_self _
    _ ≤ |c*z| * (|x-y| * (exp x + exp y)) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)
    _ ≤ _ := by
      rw [← mul_assoc,← abs_mul,show c*z*(x-y) = c*(x*z-z*y) by ring,abs_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith [sq_nonneg (|c|-|x*z-z*y|),sq_abs c,sq_abs (x*z-z*y),sq_nonneg (x*z-z*y)]

/-- Two eigenbases convert a matrix difference into scalar differences. -/
theorem mixed_difference {x y : ι → ℝ}
    (hu : Uᵀ * U = 1) (hv : Vᵀ * V = 1)
    (ha : A = U * diagonal x * Uᵀ) (hb : B = V * diagonal y * Vᵀ)
    (i j : ι) :
    (Uᵀ * (A-B) * V) i j = x i * (Uᵀ*V) i j - (Uᵀ*V) i j * y j := by
  have ha' : Uᵀ * A = diagonal x * Uᵀ := by
    rw [ha,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,one_mul]
  have hb' : B * V = V * diagonal y := by
    rw [hb,Matrix.mul_assoc,hv,mul_one]
  rw [Matrix.mul_sub,Matrix.sub_mul,ha',Matrix.mul_assoc,Matrix.mul_assoc Uᵀ B,
    hb',← Matrix.mul_assoc Uᵀ V,Matrix.sub_apply,diagonal_mul,mul_diagonal]

theorem mixed_pairing (hu : U * Uᵀ = 1) (hv : V * Vᵀ = 1)
    (hc : Cᵀ = C) (E : Matrix ι ι ℝ) :
    (C * E).trace = ∑ i, ∑ j, (Uᵀ * C * V) i j * (Uᵀ * E * V) i j := by
  have eq : ((Uᵀ * C * V)ᵀ * (Uᵀ * E * V)).trace = (C * E).trace := by
    rw [transpose_mul,transpose_mul,transpose_transpose,hc,← Matrix.mul_assoc,
      trace_mul_cycle,← Matrix.mul_assoc V,hv,one_mul,Matrix.mul_assoc C U,
      ← Matrix.mul_assoc U,hu,one_mul]
  rw [← eq,trace,Finset.sum_comm]
  simp only [diag_apply,Matrix.mul_apply,transpose_apply]

/-- The two weights in the scalar estimate give the two weighted traces. -/
theorem mixed_weight (hu : U * Uᵀ = 1)
    (hc : Cᵀ = C) {f : ι → ℝ} (hb : B = V * diagonal f * Vᵀ) :
    (C^2 * B).trace = ∑ i, ∑ j, (Uᵀ * C * V) i j ^ 2 * f j := by
  have eq : (Uᵀ * C * V)ᵀ * (Uᵀ * C * V) = Vᵀ * C^2 * V := by
    rw [transpose_mul,transpose_mul,transpose_transpose,hc,sq]
    simp only [Matrix.mul_assoc, show U * (Uᵀ * (C * V)) = C * V by
      rw [← Matrix.mul_assoc,hu,one_mul]]
  rw [hb,← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc,
    ← eq,trace]
  conv_rhs => rw [Finset.sum_comm]
  simp only [diag_apply,mul_diagonal]
  simp only [Matrix.mul_apply,transpose_apply,Finset.sum_mul,sq]
end CausalEraseGatesRaiseLinearAttentionRecall
