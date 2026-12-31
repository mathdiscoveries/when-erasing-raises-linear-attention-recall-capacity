/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.LinearTail
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral

/-!
# A Gaussian integral bound for squared projections
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

/-- Complete the square in the auxiliary real variable of Section 1.2. -/
theorem auxiliary_integral (z : ℝ) :
    (∫ y : ℝ, Real.exp (-1 * y^2) * Real.exp (2*y*z)) = Real.exp (z^2) * √π := by
  have h (y : ℝ) : Real.exp (-1 * y^2) * Real.exp (2*y*z) =
      Real.exp (z^2) * Real.exp (-1 * (y-z)^2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  simp_rw [h]
  rw [integral_const_mul, integral_sub_right_eq_self (fun y : ℝ => Real.exp (-1 * y^2)) z,
    integral_gaussian, div_one]

variable {q : ℕ} [NeZero q]

/-- Integrate the linear exponential bound against a one-dimensional Gaussian. -/
theorem square_projection_mgf (u : Direction q) {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1/2) :
    (∫ x : Direction q, Real.exp (θ*q*⟪u.val,x.val⟫_ℝ^2) ∂spherical q) ≤
      1 / √(1-2*θ) := by
  let _ := spherical_probability q
  have hq : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  let c := √(θ*q)
  have hc : c^2 = θ*q := Real.sq_sqrt (by positivity)
  let F (y : ℝ) (x : Direction q) :=
    Real.exp (-1 * y^2) * Real.exp (2*y*c*⟪u.val,x.val⟫_ℝ)
  have hp (y x) : 0 ≤ F y x := by unfold F; positivity
  have bound (y : ℝ) : (∫ x, F y x ∂spherical q) ≤ Real.exp (-(1-2*θ)*y^2) := by
    unfold F
    rw [integral_const_mul]
    refine le_trans (mul_le_mul_of_nonneg_left (projection_mgf u (2*y*c)) (Real.exp_pos _).le) ?_
    rw [← Real.exp_add, mul_pow, hc]
    apply le_of_eq
    congr 1
    field_simp
    ring
  have hb := integrable_exp_neg_mul_sq (show 0 < 1-2*θ by linarith)
  have hm : AEStronglyMeasurable (Function.uncurry F) (volume.prod (spherical q)) := by
    apply Continuous.aestronglyMeasurable
    unfold Function.uncurry F
    fun_prop
  have hi : Integrable (fun y => ∫ x, F y x ∂spherical q) := by
    refine hb.mono' hm.integral_prod_right' (.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg (hp y))]
    exact bound y
  have hF : Integrable (Function.uncurry F) (volume.prod (spherical q)) := by
    refine (integrable_prod_iff hm).mpr ⟨.of_forall fun y =>
      sphere_integrable (show Continuous (F y) by unfold F; fun_prop), ?_⟩
    simp only [Function.uncurry_apply_pair, Real.norm_of_nonneg (hp _ _)]
    exact hi
  have hh := integral_mono hi hb bound
  rw [integral_integral_swap (f := F) hF, integral_gaussian] at hh
  have he (x : Direction q) : (∫ y, F y x) =
      Real.exp (θ*q*⟪u.val,x.val⟫_ℝ^2) * √π := by
    unfold F
    simp_rw [mul_assoc (2 * _) c]
    rw [auxiliary_integral, mul_pow, hc]
  simp_rw [he] at hh
  rw [integral_mul_const, Real.sqrt_div Real.pi_pos.le] at hh
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr Real.pi_pos)
  rwa [div_mul_eq_mul_div, one_mul]

end CausalEraseGatesRaiseLinearAttentionRecall
