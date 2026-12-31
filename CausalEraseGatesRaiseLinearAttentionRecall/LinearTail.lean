/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Recurrence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Exponential moments and the upper spherical cap estimate
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
variable {q : ℕ} [NeZero q]

/-- Compare the even moments to the coefficients of a Gaussian exponential series. -/
theorem even_moment_bound (u : Direction q) (p : ℕ) :
    (∫ x : Direction q, ⟪u.val,x.val⟫_ℝ ^ (2*p) ∂spherical q) ≤
      ((2*p).factorial : ℝ) / ((2*(q:ℝ))^p * p.factorial) := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [projection_even]
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.prod_range_succ]
    refine (mul_le_mul ih (show (2*(p:ℝ)+1)/((q:ℝ)+2*p) ≤ (2*p+1)/q from
      div_le_div_of_nonneg_left (by positivity) hq (by linarith [Nat.cast_nonneg (α := ℝ) p]))
      (by positivity) (by positivity)).trans ?_
    rw [Nat.mul_succ, Nat.factorial_succ (2*p+1), Nat.factorial_succ (2*p),
        Nat.factorial_succ p, pow_succ]
    push_cast
    apply le_of_eq
    field_simp
    ring

theorem cosh_coefficient (u : Direction q) (t : ℝ) (p : ℕ) :
    (∫ x : Direction q, (t * ⟪u.val,x.val⟫_ℝ) ^ (2*p) / ((2*p).factorial : ℝ) ∂spherical q) ≤
      (t^2 / (2*(q:ℝ)))^p / p.factorial := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  simp_rw [mul_pow]
  rw [integral_div, integral_const_mul]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (even_moment_bound u p)
    (by rw [pow_mul]; positivity)) (by positivity)).trans ?_
  apply le_of_eq
  rw [pow_mul, div_pow]
  have hf : 0 < ((2*p).factorial : ℝ) := by positivity
  field_simp

theorem scalar_exp_sum (x : ℝ) :
    HasSum (fun p : ℕ => x^p / p.factorial) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (𝔸 := ℝ) x
  simp only [smul_eq_mul, inv_mul_eq_div] at h
  exact h

set_option maxHeartbeats 600000 in
/-- Symmetry permits a nonnegative series for either sign of the parameter. -/
theorem projection_series (u : Direction q) (t : ℝ) :
    HasSum (fun p : ℕ => ∫ x : Direction q,
      (t * ⟪u.val,x.val⟫_ℝ) ^ (2*p) / ((2*p).factorial : ℝ) ∂spherical q)
      (∫ x : Direction q, Real.exp (t * ⟪u.val,x.val⟫_ℝ) ∂spherical q) := by
  let a (x : Direction q) := t * ⟪u.val,x.val⟫_ℝ
  let F (p : ℕ) (x : Direction q) := (a x) ^ (2*p) / ((2*p).factorial : ℝ)
  have hneg := integral_rotate (q := q) (LinearIsometryEquiv.neg ℝ)
    (fun x => Real.exp (t * ⟪u.val,x⟫_ℝ)) (by fun_prop)
  have hn (x : EuclideanSpace ℝ (Fin q)) : LinearIsometryEquiv.neg ℝ x = -x := rfl
  simp only [hn,inner_neg_right,mul_neg] at hneg
  have he : (∫ x, Real.cosh (a x) ∂spherical q) =
      ∫ x, Real.exp (a x) ∂spherical q := by
    simp_rw [Real.cosh_eq]
    unfold a
    rw [integral_div, integral_add (sphere_integrable (by fun_prop))
      (sphere_integrable (by fun_prop)), hneg]
    ring
  have hF (p : ℕ) (x : Direction q) : 0 ≤ F p x := by
    unfold F
    rw [pow_mul]
    positivity
  have hs := (scalar_exp_sum (t^2 / (2*(q:ℝ)))).summable
  have hsum : Summable (fun p => ∫ x, F p x ∂spherical q) :=
    Summable.of_nonneg_of_le (fun p => integral_nonneg (hF p)) (cosh_coefficient u t) hs
  have hnorm : Summable (fun p => ∫ x, ‖F p x‖ ∂spherical q) := by
    simpa only [Real.norm_of_nonneg (hF _ _)] using hsum
  have ht := integral_tsum_of_summable_integral_norm
    (fun p => sphere_integrable (show Continuous (F p) by unfold F a; fun_prop)) hnorm
  have heq (x : Direction q) : ∑' p, F p x = Real.cosh (a x) := (Real.hasSum_cosh _).tsum_eq
  simp_rw [heq,he] at ht
  rw [← ht]
  exact hsum.hasSum

theorem projection_mgf (u : Direction q) (t : ℝ) :
    (∫ x : Direction q, Real.exp (t * ⟪u.val,x.val⟫_ℝ) ∂spherical q) ≤
      Real.exp (t^2 / (2*(q:ℝ))) := by
  exact hasSum_le (cosh_coefficient u t) (projection_series u t) (scalar_exp_sum _)

/-- The one-sided cap bound of Section 1.1, including zero threshold. -/
theorem cap_upper (u : Direction q) {s : ℝ} (hs : 0 ≤ s) :
    (spherical q).real {x | s ≤ ⟪u.val,x.val⟫_ℝ} ≤ Real.exp (-(q:ℝ)*s^2/2) := by
  let _ := spherical_probability q
  have hq : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  let t := (q:ℝ)*s
  have ht : 0 ≤ t := mul_nonneg hq.le hs
  have hm := mul_meas_ge_le_integral_of_nonneg
    (f := fun x : Direction q => Real.exp (t * ⟪u.val,x.val⟫_ℝ))
    (.of_forall fun _ => (Real.exp_pos _).le) (sphere_integrable (by fun_prop)) (Real.exp (t*s))
  apply le_of_mul_le_mul_left _ (Real.exp_pos (t*s))
  rw [← Real.exp_add, show t*s + -(q:ℝ)*s^2/2 = t^2/(2*(q:ℝ)) by unfold t; field_simp; ring]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (Real.exp_pos _).le)
    (hm.trans (projection_mgf u t))
  exact fun _ hx => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx ht)

end CausalEraseGatesRaiseLinearAttentionRecall
