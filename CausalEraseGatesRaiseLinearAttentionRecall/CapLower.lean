/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.LowerMoment

/-!
# Lower bounds on spherical cap probabilities by exponential tilting
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
variable {q : ℕ} [NeZero q]

/-- Split the tilted integral below the threshold, inside a narrow interval and above it. -/
theorem tilt_interval (u : Direction q) {s b t h : ℝ}
    (ht : 0 ≤ t) (hh : 0 ≤ h) :
    Real.exp (t^2/(2*(q:ℝ)) - (t^2/(2*(q:ℝ)))^2/q) ≤
    Real.exp (h*s + (t-h)^2/(2*(q:ℝ))) +
    Real.exp (-h*b + (t+h)^2/(2*(q:ℝ))) +
    (spherical q).real {x | s ≤ ⟪u.val,x.val⟫_ℝ} * Real.exp (t*b) := by
  let _ := spherical_probability q
  let X (x : Direction q) := ⟪u.val,x.val⟫_ℝ
  have hx : Continuous X := by unfold X; fun_prop
  let E := {x : Direction q | s ≤ X x}
  have hE : MeasurableSet E := measurableSet_le measurable_const hx.measurable
  let f (x : Direction q) := Real.exp (h*s) * Real.exp ((t-h)*X x)
  let g (x : Direction q) := Real.exp (-h*b) * Real.exp ((t+h)*X x)
  let k := E.indicator (fun _ => Real.exp (t*b))
  have hf := sphere_integrable (show Continuous f by unfold f; fun_prop)
  have hg := sphere_integrable (show Continuous g by unfold g; fun_prop)
  have hk : Integrable k (spherical q) := (integrable_const _).indicator hE
  refine (projection_mgf_lower u t).trans
    ((integral_mono (sphere_integrable (by fun_prop)) ((hf.add hg).add hk) ?_).trans ?_)
  · intro x
    change Real.exp (t*X x) ≤ f x + g x + k x
    have hf' : 0 ≤ f x := by unfold f; positivity
    have hg' : 0 ≤ g x := by unfold g; positivity
    by_cases hs : s ≤ X x
    · rw [show k x = _ from Set.indicator_of_mem (show x ∈ E from hs) (fun _ => Real.exp (t*b))]
      by_cases hb : X x ≤ b
      · exact le_add_of_nonneg_of_le (add_nonneg hf' hg')
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb ht))
      have he : Real.exp (t*X x) ≤ g x := by
        unfold g
        rw [← Real.exp_add, Real.exp_le_exp]
        nlinarith
      linarith [Real.exp_pos (t*b)]
    rw [show k x = 0 from Set.indicator_of_notMem (show x ∉ E from hs) _]
    have he : Real.exp (t*X x) ≤ f x := by
      unfold f
      rw [← Real.exp_add,Real.exp_le_exp]
      nlinarith
    linarith
  simp only [Pi.add_apply]
  rw [integral_add (show Integrable (fun x => f x + g x) (spherical q) from hf.add hg) hk,integral_add hf hg]
  unfold f g k
  rw [integral_indicator_const _ hE, smul_eq_mul,integral_const_mul,integral_const_mul,
    Real.exp_add,Real.exp_add]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (projection_mgf u _) (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_left (projection_mgf u _) (Real.exp_pos _).le)) le_rfl

/-- Finite version of Section 1.6 with explicit slack and no density formula. -/
theorem cap_lower (u : Direction q) {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s)
    (hsmall : (1+a)^4*s^2 ≤ a^2) (hlarge : 4 ≤ a^2*((q:ℝ)*s^2/2)) :
    Real.exp (-((1+2*a)^2*((q:ℝ)*s^2/2))) ≤
      (spherical q).real {x | s ≤ ⟪u.val,x.val⟫_ℝ} := by
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  let V := (q:ℝ)*s^2/2
  let z := (1+a)^2*V
  let A := a^2*V
  let b := (1+2*a)*s
  let t := (1+a)*q*s
  let h := a*q*s
  have ht := tilt_interval u (s := s) (b := b) (t := t) (h := h)
    (by unfold t; positivity) (by unfold h; positivity)
  rw [show t^2/(2*(q:ℝ)) = z by unfold t z V; field_simp,
    show h*s + (t-h)^2/(2*(q:ℝ)) = z-A by unfold t h z A V; field_simp; ring,
    show -h*b + (t+h)^2/(2*(q:ℝ)) = z-A by unfold t h z A V b; field_simp; ring] at ht
  have hz : z^2/q ≤ A/2 := by
    unfold z A V
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hsmall (sq_nonneg s)]
  have h3 : 3 * Real.exp (z-A) ≤ Real.exp (z - z^2/q) := by
    have he : 3 ≤ Real.exp (A/2) := by
      change 4 ≤ A at hlarge
      linarith [Real.add_one_le_exp (A/2)]
    refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith
  apply le_of_mul_le_mul_right _ (Real.exp_pos (t*b))
  rw [← Real.exp_add, show -((1+2*a)^2*((q:ℝ)*s^2/2)) + t*b = z-A by
    unfold t b z V A; ring]
  linarith

end CausalEraseGatesRaiseLinearAttentionRecall
