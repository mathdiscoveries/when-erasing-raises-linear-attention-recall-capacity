/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Quadratic

/-!
# One-coordinate integration for the quadratic transform of a random vector
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [BorelSpace Ω]
    [CompactSpace Ω] [SecondCountableTopology Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- The background exponent keeps the other coordinates fixed in §4.1(ii). -/
theorem gaussian_step {g z : Ω → ℝ} (hg : Continuous g) (hz : Continuous z)
    {b a : ℝ} (ha : 4*a < 1)
    (h : ∀ t : ℝ, (∫ x, Real.exp (g x + t*z x) ∂μ) ≤ Real.exp (b+a*t^2)) :
    (∫ x, Real.exp (g x + (z x)^2) ∂μ) ≤ Real.exp b / √(1-4*a) := by
  let F (y : ℝ) (x : Ω) := Real.exp (-1*y^2) * Real.exp (g x + 2*y*z x)
  have hp (y x) : 0 ≤ F y x := by unfold F; positivity
  have bound (y : ℝ) : (∫ x, F y x ∂μ) ≤ Real.exp b * Real.exp (-(1-4*a)*y^2) := by
    unfold F
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (h (2*y)) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hb := (integrable_exp_neg_mul_sq (show 0 < 1-4*a by linarith)).const_mul (Real.exp b)
  have hm : AEStronglyMeasurable (Function.uncurry F) (volume.prod μ) := by
    apply Continuous.aestronglyMeasurable
    unfold Function.uncurry F
    fun_prop
  have hi : Integrable (fun y => ∫ x, F y x ∂μ) := by
    refine hb.mono' hm.integral_prod_right' (.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg (hp y))]
    exact bound y
  have hF : Integrable (Function.uncurry F) (volume.prod μ) := by
    refine (integrable_prod_iff hm).mpr ⟨.of_forall fun y => ?_, ?_⟩
    · exact (show Continuous (F y) by unfold F; fun_prop).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simp only [Function.uncurry_apply_pair, Real.norm_of_nonneg (hp _ _)]
    exact hi
  have hh := integral_mono hi hb bound
  rw [integral_integral_swap (f := F) hF, integral_const_mul,integral_gaussian] at hh
  have he (x : Ω) : (∫ y, F y x) = Real.exp (g x + (z x)^2) * √π := by
    unfold F
    simp_rw [Real.exp_add,mul_left_comm (Real.exp (-1*_)) (Real.exp (g x))]
    rw [integral_const_mul,auxiliary_integral,mul_assoc]
  simp_rw [he] at hh
  rw [integral_mul_const, Real.sqrt_div Real.pi_pos.le] at hh
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr Real.pi_pos)
  rw [div_mul_eq_mul_div, ← mul_div_assoc] at *
  assumption

end CausalEraseGatesRaiseLinearAttentionRecall
