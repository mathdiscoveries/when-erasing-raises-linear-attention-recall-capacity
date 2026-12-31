/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Adaptive
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# An exponential potential for Euclidean martingale increments
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The tangent term vanishes on integration against a centered increment. -/
theorem radial_step (x y : E) (hy : ‖y‖ ≤ 1/2) (s : ℝ) :
    exp (√(1+‖x+y‖^2) - s) ≤ exp (√(1+‖x‖^2) - s) *
      (1 + ⟪x,y⟫_ℝ / √(1+‖x‖^2) + 5*‖y‖^2) := by
  let a := √(1+‖x‖^2)
  let b := √(1+‖x+y‖^2)
  have ha : 1 ≤ a := Real.one_le_sqrt.mpr (by nlinarith)
  have hap : 0 < a := by linarith
  have hs : a^2 = 1+‖x‖^2 := Real.sq_sqrt (by positivity)
  have ht : b^2 = 1+‖x+y‖^2 := Real.sq_sqrt (by positivity)
  rw [norm_add_sq_real] at ht
  have hxy : |⟪x,y⟫_ℝ / a| ≤ ‖y‖ := by
    rw [abs_div,abs_of_pos hap,div_le_iff₀ hap,mul_comm]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (by nlinarith [norm_nonneg x] : ‖x‖ ≤ a) (norm_nonneg _))
  have h : b-a ≤ ⟪x,y⟫_ℝ / a + ‖y‖^2 := by
    rw [← sub_le_iff_le_add,le_div_iff₀ hap]
    nlinarith [sq_nonneg (b-a),mul_le_mul_of_nonneg_right ha (sq_nonneg ‖y‖)]
  have h' : |⟪x,y⟫_ℝ / a + ‖y‖^2| ≤ 2*‖y‖ := by
    rw [abs_le] at hxy ⊢
    constructor <;> nlinarith [norm_nonneg y]
  have he := (le_abs_self _).trans
    (Real.abs_exp_sub_one_sub_id_le (h'.trans (by linarith)))
  have hq := pow_le_pow_left₀ (abs_nonneg _) h' 2
  rw [sq_abs] at hq
  change exp (b-s) ≤ exp (a-s) * (1 + ⟪x,y⟫_ℝ / a + 5*‖y‖^2)
  rw [show b-s = a-s+(b-a) by ring, Real.exp_add]
  exact mul_le_mul_of_nonneg_left ((exp_le_exp.mpr h).trans (by linarith)) (exp_pos _).le

/-- Capping at one charges exceptional large increments directly to their probability. -/
theorem radial_majorant (x : E) (s : ℝ) :
    ∃ u : E, ∀ y : E, min (exp (√(1+‖x+y‖^2)-s)) 1 ≤
      min (exp (√(1+‖x‖^2)-s)) 1 * (1 + ⟪u,y⟫_ℝ + 5*‖y‖^2) +
        (if 1/2 < ‖y‖ then 1 else 0) := by
  by_cases h : exp (√(1+‖x‖^2)-s) ≤ 1
  · let a := √(1+‖x‖^2)
    have ha : 0 < a := by unfold a; positivity
    refine ⟨a⁻¹ • x, fun y => ?_⟩
    rw [min_eq_left h,real_inner_smul_left,inv_mul_eq_div]
    split
    · have hi : |⟪x,y⟫_ℝ / a| ≤ ‖y‖ := by
        rw [abs_div,abs_of_pos ha,div_le_iff₀ ha,mul_comm]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
          (Real.le_sqrt_of_sq_le (by linarith)) (norm_nonneg _))
      exact (min_le_right _ _).trans (le_add_of_nonneg_left
        (mul_nonneg (exp_pos _).le (by nlinarith [(abs_le.mp hi).1,sq_nonneg (‖y‖-1)])))
    · next hn =>
        rw [add_zero]
        exact (min_le_left _ _).trans (radial_step x y (le_of_not_gt hn) s)
  refine ⟨0, fun y => ?_⟩
  rw [min_eq_right (le_of_not_ge h),inner_zero_left,add_zero,one_mul]
  exact (min_le_right _ _).trans (le_add_of_le_of_nonneg
    (le_add_of_nonneg_right (by positivity)) (by split <;> norm_num))

end CausalEraseGatesRaiseLinearAttentionRecall
