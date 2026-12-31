/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Sphere
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Reflection identities for spherical moments
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
variable {q : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin q)

/-- Section 1.1. Reflect the factor of odd degree while fixing the other one. -/
theorem orthogonal_odd (u v : V) (hu : ⟪u, v⟫_ℝ = 0) (p : ℕ) :
    (∫ x : Direction q, ⟪u, x.val⟫_ℝ ^ (2*p+1) * ⟪v, x.val⟫_ℝ ∂spherical q) = 0 := by
  let U := Submodule.reflection (ℝ ∙ u)ᗮ
  have a : U (-u) = u := by
    rw [map_neg, show U u = -u from Submodule.reflection_orthogonalComplement_singleton_eq_neg u,
      neg_neg]
  have b : U v = v := Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hu)
  have h := integral_rotate U (fun x => ⟪u, x⟫_ℝ ^ (2*p+1) * ⟪v, x⟫_ℝ) (by fun_prop)
  have f (x : V) : ⟪u, U x⟫_ℝ = -⟪u, x⟫_ℝ := by
    simpa only [a,inner_neg_left] using U.inner_map_map (-u) x
  have g (x : V) : ⟪v, U x⟫_ℝ = ⟪v, x⟫_ℝ := by
    simpa only [b] using U.inner_map_map v x
  have odd : Odd (2*p+1) := ⟨p,rfl⟩
  simp_rw [f,g,odd.neg_pow,neg_mul,integral_neg] at h
  linarith

variable [NeZero q]

/-- Compactness supplies a single dominating constant near the origin. -/
theorem sphere_deriv {F D : ℝ → Direction q → ℝ}
    (hc : ∀ t, Continuous (F t))
    (hd : Continuous (fun z : ℝ × Direction q => D z.1 z.2))
    (h : ∀ x t, HasDerivAt (fun s => F s x) (D t x) t) :
    HasDerivAt (fun t => ∫ x, F t x ∂spherical q) (∫ x, D 0 x ∂spherical q) 0 := by
  let _ := spherical_probability q
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1) |>.prod
    (isCompact_univ (X := Direction q))).exists_bound_of_continuousOn hd.continuousOn
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (bound := fun _ => C) (Icc_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one)
    (.of_forall fun t => (hc t).aestronglyMeasurable) (sphere_integrable (hc 0))
    (hd.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (.of_forall fun x t ht => hC (t,x) ⟨ht,Set.mem_univ _⟩)
    (integrable_const _) (.of_forall fun x t _ => h x t)).2

omit [NeZero q] in
/-- Tilt two coordinate axes in opposite directions, preserving orthogonality. -/
theorem tilted_odd {i j : Fin q} (hij : i ≠ j) (p : ℕ) (t : ℝ) :
    (∫ x : Direction q, (x.val i + t * x.val j) ^ (2*p+1) *
      (x.val j - t * x.val i) ∂spherical q) = 0 := by
  let e (k : Fin q) := EuclideanSpace.single k (1 : ℝ)
  have h : ⟪e i + t • e j, e j - t • e i⟫_ℝ = 0 := by
    simp [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      e, EuclideanSpace.inner_single_left, hij, hij.symm]
  simpa [inner_add_left, inner_sub_left, real_inner_smul_left, e,
    EuclideanSpace.inner_single_left] using orthogonal_odd _ _ h p

theorem mixed_moment {i j : Fin q} (hij : i ≠ j) (p : ℕ) :
    ((2:ℝ)*p+1) * (∫ x : Direction q, x.val i ^ (2*p) * x.val j ^ 2 ∂spherical q) =
      ∫ x : Direction q, x.val i ^ (2*p+2) ∂spherical q := by
  let F (t : ℝ) (x : Direction q) := (x.val i + t*x.val j) ^ (2*p+1) * (x.val j - t*x.val i)
  let D (t : ℝ) (x : Direction q) :=
    ((2:ℝ)*p+1) * (x.val i + t*x.val j) ^ (2*p) * x.val j * (x.val j - t*x.val i) -
      (x.val i + t*x.val j) ^ (2*p+1) * x.val i
  have h : ∀ x t, HasDerivAt (fun s => F s x) (D t x) t := by
    intro x t
    have ha := (((hasDerivAt_id' t).mul_const (x.val j)).const_add (x.val i)).pow (2*p+1)
    have hb := ((hasDerivAt_id' t).mul_const (x.val i)).const_sub (x.val j)
    simpa [F, D, sub_eq_add_neg, Pi.pow_def, Pi.mul_def] using! (ha.mul hb)
  have hd := sphere_deriv (F := F) (D := D) (by unfold F; intros; fun_prop)
    (by unfold D; fun_prop) h
  have hf : (fun t => ∫ x, F t x ∂spherical q) = fun _ => 0 := funext (tilted_odd hij p)
  rw [hf] at hd
  have hz := hd.unique (hasDerivAt_const (0:ℝ) (0:ℝ))
  have he (x : Direction q) : D 0 x =
      ((2:ℝ)*p+1) * (x.val i ^ (2*p) * x.val j ^ 2) - x.val i ^ (2*p+2) := by
    unfold D
    ring
  simp_rw [he] at hz
  rw [integral_sub (sphere_integrable (by fun_prop)) (sphere_integrable (by fun_prop)),
    integral_const_mul] at hz
  exact sub_eq_zero.mp hz

end CausalEraseGatesRaiseLinearAttentionRecall
