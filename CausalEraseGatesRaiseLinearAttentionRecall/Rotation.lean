/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import CausalEraseGatesRaiseLinearAttentionRecall.Moments

/-!
# Infinitesimal rotations of the spherical law
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
variable {q : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin q)
local notation "W" => Fin q → ℝ

/-- Compose two reflections to generate the coordinate rotation for Section 1.3. -/
theorem plane_path {i j : Fin q} (hij : i ≠ j) :
    ∃ U D : ℝ → V → W,
      (∀ t, ∃ R : V ≃ₗᵢ[ℝ] V, ∀ x, U t x = (R x).ofLp) ∧
      Continuous (fun z : ℝ × V => U z.1 z.2) ∧
      Continuous (fun z : ℝ × V => D z.1 z.2) ∧
      (∀ x t k, HasDerivAt (fun s => U s x k) (D t x k) t) ∧
      (∀ x, U 0 x = x.ofLp) ∧
      ∀ x, D 0 x = (2*x i) • Pi.single j 1 - (2*x j) • Pi.single i 1 := by
  let e (k : Fin q) := EuclideanSpace.single k (1:ℝ)
  let a (t : ℝ) (x : V) := 2 * (x i - t*x j) / (1+t^2)
  let b (t : ℝ) (x : V) :=
    (2 * (-x j) * (1+t^2) - 2 * (x i - t*x j) * (2*t)) / (1+t^2)^2
  let U (t : ℝ) (x : V) (k : Fin q) :=
    x k - 2*x i * e i k + a t x * (e i k + t * e j k)
  let D (t : ℝ) (x : V) (k : Fin q) :=
    b t x * (e i k + t * e j k) + a t x * e j k
  have hp (t : ℝ) : 1 + t^2 ≠ 0 := by positivity
  refine ⟨U,D,?_,?_,?_,?_,?_,?_⟩
  · intro t
    let R := Submodule.reflection (ℝ ∙ e i)ᗮ
    let v := e i + t • e j
    have hv : ‖v‖^2 = 1+t^2 := by
      rw [← real_inner_self_eq_norm_sq]
      unfold v
      rw [inner_add_left,inner_add_right,inner_add_right,real_inner_smul_left,
        real_inner_smul_left,real_inner_smul_right,real_inner_smul_right]
      simp [e,EuclideanSpace.inner_single_left,hij,hij.symm,sq]
    have he (x : V) (k : Fin q) : R x k = x k - 2*x i * e i k := by
      have h : ‖e i‖ = 1 := EuclideanSpace.orthonormal_single.1 _
      rw [show R x = _ from Submodule.reflection_orthogonal_apply _ _,
        Submodule.reflection_singleton_apply,h]
      simp [e,EuclideanSpace.inner_single_left]
    refine ⟨R.trans (Submodule.reflection (ℝ ∙ v)ᗮ),fun x => ?_⟩
    have hd : ⟪v,R x⟫_ℝ = -(x i - t*x j) := by
      simp [v,inner_add_left,real_inner_smul_left,
        show ∀ k, ⟪e k,R x⟫_ℝ = R x k by simp [e,EuclideanSpace.inner_single_left],
        he]
      simp [e,hij.symm]
      ring
    ext k
    change U t x k = (Submodule.reflection (ℝ ∙ v)ᗮ (R x)) k
    rw [Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply,hd]
    have hc : (RCLike.ofReal ‖v‖ : ℝ) ^ 2 = 1+t^2 := hv
    rw [hc]
    simp [v,U,a,he]
    ring
  · unfold U a
    fun_prop (disch := intro z; positivity)
  · unfold D a b
    fun_prop (disch := intro z; positivity)
  · intro x t k
    have ha : HasDerivAt (fun s => a s x) (b t x) t := by
      have H := ((((hasDerivAt_id' t).mul_const (x j)).const_sub (x i)).const_mul 2).div
        (((hasDerivAt_id' t).pow 2).const_add 1) (hp t)
      simpa [a,b,Pi.div_def] using! H
    have H := (ha.mul (((hasDerivAt_id' t).mul_const (e j k)).const_add (e i k))).const_add
      (x k - 2*x i * e i k)
    simpa [U,D,Pi.mul_def] using! H
  · intro x
    ext k
    simp [U,a]
  · intro x
    ext k
    by_cases hi : k = i <;> by_cases hj : k = j <;>
      simp [D,b,a,e,hi,hj,hij,hij.symm]

end CausalEraseGatesRaiseLinearAttentionRecall
