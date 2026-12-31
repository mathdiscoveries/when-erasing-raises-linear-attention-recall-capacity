/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Negative
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Exponential moments for robust empirical covariance bounds
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
variable {q : ℕ} [NeZero q]

/-- Truncating at one permits arbitrary deletion of a small fraction of the
observations without a union bound over deleted sets. -/
theorem truncated_transform (u : Direction q) {θ : ℝ} (hθ : 0 ≤ θ) :
    (∫ x : Direction q, Real.exp (-(min 1 (θ*((q:ℝ)*⟪u.val,x.val⟫_ℝ^2)))) ∂spherical q) ≤
      Real.exp (-θ+3*θ^2/2) := by
  let _ := spherical_probability q
  let Z (x : Direction q) := (q:ℝ)*⟪u.val,x.val⟫_ℝ^2
  have hc : Continuous Z := by unfold Z; fun_prop
  have h1 : (∫ x, Z x ∂spherical q) = 1 := by
    unfold Z
    rw [integral_const_mul,second_moment]
    exact mul_one_div_cancel (Nat.cast_ne_zero.mpr (NeZero.ne q))
  have h2 : (∫ x, (Z x)^2 ∂spherical q) ≤ 3 := scaled_fourth u
  refine le_trans (b := ∫ x, 1 - θ*Z x + (θ^2/2)*(Z x)^2 ∂spherical q)
    (integral_mono (sphere_integrable (by fun_prop)) (sphere_integrable (by fun_prop)) ?_) ?_
  · intro x
    change Real.exp (-(min 1 (θ*Z x))) ≤ _
    rcases le_total (θ*Z x) 1 with h|h
    · rw [min_eq_right h]
      have hx : 0 ≤ Z x := by unfold Z; positivity
      exact (negative_exp_bound (mul_nonneg hθ hx)).trans (by apply le_of_eq; ring)
    · rw [min_eq_left h]
      refine (negative_exp_bound zero_le_one).trans ?_
      nlinarith [sq_nonneg (θ*Z x - 1)]
  rw [integral_add (sphere_integrable (by fun_prop)) (sphere_integrable (by fun_prop)),
    integral_sub (integrable_const _) (sphere_integrable (by fun_prop)),
    integral_const_mul,h1,integral_const_mul,integral_const,probReal_univ,one_smul]
  linarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg θ), Real.add_one_le_exp (-θ+3*θ^2/2)]

/-- Product-law Chernoff estimate for the two directions of Section 4.1(i). -/
theorem projection_chernoff (m : ℕ) {f : Direction q → ℝ} (hf : Continuous f)
    {b : ℝ} (hb : (∫ x, Real.exp (f x) ∂spherical q) ≤ Real.exp b) (a : ℝ) :
    (Measure.pi fun _ : Fin m => spherical q).real {x | (m:ℝ)*a ≤ ∑ i, f (x i)} ≤
      Real.exp (m*(b-a)) := by
  let _ := spherical_probability q
  let μ := Measure.pi fun _ : Fin m => spherical q
  let F (x : Fin m → Direction q) := Real.exp (∑ i, f (x i))
  have hi : Integrable F μ := (show Continuous F by unfold F; fun_prop).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  apply le_of_mul_le_mul_left _ (Real.exp_pos (m*a))
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (Real.exp_pos _).le).trans
    ((mul_meas_ge_le_integral_of_nonneg (f := F)
      (.of_forall fun _ => (Real.exp_pos _).le) hi _).trans ?_)
  · exact fun _ h => Real.exp_le_exp.mpr h
  rw [← Real.exp_add,show (m:ℝ)*a + m*(b-a) = m*b by ring, Real.exp_nat_mul]
  unfold F μ
  simp_rw [Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun _ : Fin m => fun x => Real.exp (f x)),
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact pow_le_pow_left₀ (integral_nonneg (fun _ => (Real.exp_pos _).le)) hb _

end CausalEraseGatesRaiseLinearAttentionRecall
