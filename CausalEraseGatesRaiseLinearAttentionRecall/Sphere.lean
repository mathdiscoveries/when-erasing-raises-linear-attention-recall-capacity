/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Readout
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Orthogonal invariance and projections of the spherical law
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
open scoped Pointwise InnerProductSpace RealInnerProductSpace

variable {q : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin q)

/-- Pass from the volume of truncated cones to the normalized angular law. -/
theorem angular_invariance (U : V ≃ₗᵢ[ℝ] V) (g : Direction q → Direction q)
    (hg : ∀ x, (g x).val = U x.val) :
    MeasurePreserving g (spherical q) (spherical q) := by
  have hgc : Continuous g :=
    continuous_induced_rng.mpr (show Continuous (fun x => (g x).val) by
      simp_rw [hg]
      exact U.continuous.comp continuous_subtype_val)
  refine ⟨hgc.measurable, Measure.ext fun s hs => ?_⟩
  have cone : Set.Ioo (0 : ℝ) 1 • (Subtype.val '' (g ⁻¹' s)) =
      U ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext y
    constructor
    · rintro ⟨t,ht,_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨t,ht,_,⟨g x,hx,rfl⟩, by rw [hg,map_smul]⟩
    · rintro ⟨t,ht,_,⟨x,hx,rfl⟩,he⟩
      let z : Direction q := ⟨U.symm x.val, mem_sphere_zero_iff_norm.mpr
        ((U.symm.norm_map _).trans (mem_sphere_zero_iff_norm.mp x.property))⟩
      have hz : g z = x := Subtype.ext ((hg z).trans (U.apply_symm_apply _))
      refine ⟨t,ht,_,⟨z,show g z ∈ s by rwa [hz],rfl⟩, U.injective ?_⟩
      rw [map_smul, ← hg, hz]
      exact he
  rw [Measure.map_apply hgc.measurable hs]
  unfold spherical
  rw [Measure.smul_apply, Measure.smul_apply, Measure.toSphere_apply' _ (hgc.measurable hs),
    Measure.toSphere_apply' _ hs, cone,
    U.measurePreserving.measure_preimage_emb U.toHomeomorph.measurableEmbedding]

theorem integral_rotate (U : V ≃ₗᵢ[ℝ] V) (f : V → ℝ) (hf : Continuous f) :
    (∫ x : Direction q, f (U x.val) ∂spherical q) =
      ∫ x : Direction q, f x.val ∂spherical q := by
  let g : Direction q → Direction q := fun x =>
    ⟨U x.val, mem_sphere_zero_iff_norm.mpr
      ((U.norm_map _).trans (mem_sphere_zero_iff_norm.mp x.property))⟩
  have h := angular_invariance U g (fun _ => rfl)
  have e := integral_map (μ := spherical q) h.measurable.aemeasurable
    (f := fun x : Direction q => f x.val)
    (hf.comp continuous_subtype_val).aestronglyMeasurable
  rw [h.map_eq] at e
  exact e.symm

theorem direction_moment (u v : V) (hu : ‖u‖ = ‖v‖) (p : ℕ) :
    (∫ x : Direction q, ⟪u, x.val⟫_ℝ ^ p ∂spherical q) =
      ∫ x : Direction q, ⟪v, x.val⟫_ℝ ^ p ∂spherical q := by
  let U := Submodule.reflection (ℝ ∙ (u - v))ᗮ
  have huv : U u = v := Submodule.reflection_sub hu
  rw [← integral_rotate U (fun x => ⟪v, x⟫_ℝ ^ p) (by fun_prop)]
  simp_rw [← huv, U.inner_map_map]

theorem sphere_integrable [NeZero q] {f : Direction q → ℝ} (hf : Continuous f) :
    Integrable f (spherical q) := by
  let _ := spherical_probability q
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem second_moment [NeZero q] (u : Direction q) :
    (∫ x : Direction q, ⟪u.val, x.val⟫_ℝ ^ 2 ∂spherical q) = 1 / (q : ℝ) := by
  let _ := spherical_probability q
  have hi (i : Fin q) : (∫ x : Direction q, (x.val i)^2 ∂spherical q) =
      ∫ x : Direction q, ⟪u.val, x.val⟫_ℝ ^ 2 ∂spherical q := by
    have h : ‖EuclideanSpace.single i (1 : ℝ)‖ = ‖u.val‖ :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin q) |>.1 i).trans
        (mem_sphere_zero_iff_norm.mp u.property).symm
    simpa [EuclideanSpace.inner_single_left] using direction_moment _ _ h 2
  rw [eq_div_iff (by exact_mod_cast NeZero.ne q : (q : ℝ) ≠ 0), mul_comm]
  have hs (x : Direction q) : ∑ i, x.val i ^ 2 = 1 := by
    simpa [dotProduct,sq] using unit_dot x
  have he := integral_finsetSum (μ := spherical q) Finset.univ
    (f := fun (i : Fin q) (x : Direction q) => x.val i ^ 2)
    (fun _ _ => sphere_integrable (by fun_prop))
  simp_rw [hs, hi] at he
  simpa using he.symm

end CausalEraseGatesRaiseLinearAttentionRecall
