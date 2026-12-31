/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Moments

/-!
# Exact spherical projection moments by summing the mixed moments
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
variable {q : ℕ} [NeZero q]

/-- Section 1.1. The diagonal summand supplies the extra term in the denominator. -/
theorem coordinate_recurrence (i : Fin q) (p : ℕ) :
    ((q:ℝ)+2*p) * (∫ x : Direction q, x.val i ^ (2*p+2) ∂spherical q) =
      (2*(p:ℝ)+1) * ∫ x : Direction q, x.val i ^ (2*p) ∂spherical q := by
  let f := fun (j : Fin q) (x : Direction q) => x.val i ^ (2*p) * x.val j ^ 2
  let a := ∫ x : Direction q, x.val i ^ (2*p+2) ∂spherical q
  have h (j : Fin q) : (2*(p:ℝ)+1) * (∫ x, f j x ∂spherical q) =
      a + (if i = j then 2*(p:ℝ)*a else 0) := by
    by_cases hij : i = j
    · subst j
      have he : (∫ x, f i x ∂spherical q) = a := by simp only [a,f,pow_add]
      simp only [↓reduceIte, he]
      ring
    simp only [hij, ↓reduceIte, add_zero]
    exact mixed_moment hij p
  have hf (x : Direction q) : ∑ j, f j x = x.val i ^ (2*p) := by
    have hs : ∑ j, x.val j ^ 2 = 1 := by simpa [dotProduct,sq] using unit_dot x
    simp only [f, ← Finset.mul_sum, hs, mul_one]
  have sum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => h j)
  rw [← Finset.mul_sum, ← integral_finsetSum _ (fun j _ => sphere_integrable
    (show Continuous (f j) by unfold f; fun_prop)), Finset.sum_add_distrib] at sum
  simp_rw [hf] at sum
  simpa [add_mul, a] using sum.symm

theorem projection_recurrence (u : Direction q) (p : ℕ) :
    ((q:ℝ)+2*p) * (∫ x : Direction q, ⟪u.val,x.val⟫_ℝ ^ (2*p+2) ∂spherical q) =
      (2*(p:ℝ)+1) * ∫ x : Direction q, ⟪u.val,x.val⟫_ℝ ^ (2*p) ∂spherical q := by
  let i : Fin q := 0
  have h : ‖u.val‖ = ‖EuclideanSpace.single i (1 : ℝ)‖ :=
    (mem_sphere_zero_iff_norm.mp u.property).trans
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin q) |>.1 i).symm
  rw [direction_moment _ _ h, direction_moment u.val _ h]
  simpa [EuclideanSpace.inner_single_left] using coordinate_recurrence i p

theorem projection_even (u : Direction q) (p : ℕ) :
    (∫ x : Direction q, ⟪u.val,x.val⟫_ℝ ^ (2*p) ∂spherical q) =
      ∏ k ∈ Finset.range p, (2*(k:ℝ)+1)/((q:ℝ)+2*k) := by
  let _ := spherical_probability q
  have hq : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.prod_range_succ, ← ih, Nat.mul_succ, ← mul_div_assoc,
      eq_div_iff (by positivity), mul_comm, mul_comm _ (2*(p:ℝ)+1)]
    exact projection_recurrence u p

omit [NeZero q] in
theorem projection_odd (u : Direction q) (p : ℕ) :
    (∫ x : Direction q, ⟪u.val,x.val⟫_ℝ ^ (2*p+1) ∂spherical q) = 0 := by
  have h := integral_rotate (q := q) (LinearIsometryEquiv.neg ℝ)
    (fun x => ⟪u.val,x⟫_ℝ ^ (2*p+1)) (by fun_prop)
  have odd : Odd (2*p+1) := ⟨p,rfl⟩
  have hn (x : EuclideanSpace ℝ (Fin q)) : LinearIsometryEquiv.neg ℝ x = -x := rfl
  simp only [hn, inner_neg_right, odd.neg_pow, integral_neg] at h
  linarith

end CausalEraseGatesRaiseLinearAttentionRecall
