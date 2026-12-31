/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Quadratic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Negative exponential moments of squared projections
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

theorem negative_exp_bound {z : ℝ} (hz : 0 ≤ z) :
    Real.exp (-z) ≤ 1 - z + z^2/2 := by
  let f (x : ℝ) := 1 - x + x^2/2 - Real.exp (-x)
  have hd (x : ℝ) : HasDerivAt f (x-1+Real.exp (-x)) x := by
    unfold f
    convert! (((hasDerivAt_id' x).const_sub 1).add
      (((hasDerivAt_id' x).pow 2).div_const 2)).sub
        ((hasDerivAt_id' x).neg.exp) using 1
    norm_num
    ring
  have hm : Monotone f := monotone_of_hasDerivAt_nonneg hd
    (fun x => show 0 ≤ x-1+Real.exp (-x) by linarith [Real.add_one_le_exp (-x)])
  have hh := hm hz
  simp [f] at hh
  linarith

variable {q : ℕ} [NeZero q]

theorem scaled_fourth (u : Direction q) :
    (∫ x : Direction q, ((q:ℝ)*⟪u.val,x.val⟫_ℝ^2)^2 ∂spherical q) ≤ 3 := by
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have h := projection_recurrence u 1
  norm_num at h
  rw [second_moment] at h
  simp_rw [mul_pow, ← pow_mul, integral_const_mul]
  rw [show (2:ℕ)*2 = 4 from rfl,show (∫ x : Direction q, ⟪u.val,x.val⟫_ℝ^4 ∂spherical q)
      = (3*(1/(q:ℝ))) / (q+2) by rw [eq_div_iff (by positivity),mul_comm]; exact h]
  field_simp
  linarith

/-- The lower-tail transform in Section 1.2 uses only two even moments. -/
theorem negative_square_mgf (u : Direction q) {θ : ℝ} (hθ : 0 ≤ θ) :
    (∫ x : Direction q, Real.exp (-(θ*((q:ℝ)*⟪u.val,x.val⟫_ℝ^2))) ∂spherical q) ≤
      1 - θ + 3*θ^2/2 ∧ 1 - θ + 3*θ^2/2 ≤ Real.exp (-θ+3*θ^2/2) := by
  let _ := spherical_probability q
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  let Z (x : Direction q) := (q:ℝ)*⟪u.val,x.val⟫_ℝ^2
  have hc : Continuous Z := by unfold Z; fun_prop
  have h1 : (∫ x, Z x ∂spherical q) = 1 := by
    unfold Z
    rw [integral_const_mul,second_moment]
    field_simp
  have h2 : (∫ x, (Z x)^2 ∂spherical q) ≤ 3 := scaled_fourth u
  refine ⟨?_,by linarith [Real.add_one_le_exp (-θ+3*θ^2/2)]⟩
  refine le_trans (b := ∫ x, 1 - θ*Z x + (θ^2/2)*(Z x)^2 ∂spherical q)
    (integral_mono (sphere_integrable (by fun_prop)) (sphere_integrable (by fun_prop)) ?_) ?_
  · intro x
    have hx : 0 ≤ Z x := by unfold Z; positivity
    exact (negative_exp_bound (mul_nonneg hθ hx)).trans (by apply le_of_eq; ring)
  rw [integral_add (sphere_integrable (by fun_prop)) (sphere_integrable (by fun_prop)),
    integral_sub (integrable_const _) (sphere_integrable (by fun_prop)),
    integral_const_mul,h1,integral_const_mul,integral_const,probReal_univ,one_smul]
  linarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg θ)]

end CausalEraseGatesRaiseLinearAttentionRecall
