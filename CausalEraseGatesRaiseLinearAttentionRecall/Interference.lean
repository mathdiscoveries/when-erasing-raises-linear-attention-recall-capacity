/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Quadratic
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Exponential bounds for noise from independent key-value pairs
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
variable {r d m : ℕ} [NeZero r] [NeZero d]

omit [NeZero d] in
theorem linear_mgf (y : EuclideanSpace ℝ (Fin r)) (t : ℝ) :
    (∫ v : Direction r, Real.exp (t * ⟪y,v.val⟫_ℝ) ∂spherical r) ≤
      Real.exp ((t*‖y‖)^2 / (2*(r:ℝ))) := by
  let _ := spherical_probability r
  by_cases hy : y = 0
  · simp [hy]
  let u : Direction r := ⟨NormedSpace.normalize y,
    mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hy)⟩
  have h (v : Direction r) : t * ‖y‖ * ⟪u.val,v.val⟫_ℝ = t * ⟪y,v.val⟫_ℝ := by
    rw [mul_assoc, ← real_inner_smul_left, show ‖y‖ • u.val = y from
      NormedSpace.norm_smul_normalize y]
  have hm := projection_mgf u (t*‖y‖)
  simp_rw [h] at hm
  exact hm

/-- Section 2, first condition on the noise key and integrate out its value. -/
theorem product_mgf (y : EuclideanSpace ℝ (Fin r)) (u : Direction d)
    (t : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1/2)
    (h : (t*‖y‖)^2 / (2*(r:ℝ)) ≤ θ*d) :
    (∫ z : Direction d × Direction r,
      Real.exp (t * (⟪y,z.2.val⟫_ℝ * ⟪u.val,z.1.val⟫_ℝ))
      ∂(spherical d).prod (spherical r)) ≤ 1 / √(1-2*θ) := by
  let _ := spherical_probability r
  let _ := spherical_probability d
  let f (z : Direction d × Direction r) :=
    Real.exp (t * (⟪y,z.2.val⟫_ℝ * ⟪u.val,z.1.val⟫_ℝ))
  have hf : Integrable f ((spherical d).prod (spherical r)) :=
    (show Continuous f by unfold f; fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_prod f hf]
  refine le_trans (integral_mono hf.integral_prod_left (sphere_integrable (by fun_prop)) ?_)
    (square_projection_mgf u hθ hθ')
  intro k
  have he (v : Direction r) : f (k,v) =
      Real.exp (t*⟪u.val,k.val⟫_ℝ * ⟪y,v.val⟫_ℝ) := by
    unfold f
    congr 1
    ring
  simp only [he]
  refine (linear_mgf y _).trans (Real.exp_le_exp.mpr ?_)
  convert! mul_le_mul_of_nonneg_right h (sq_nonneg ⟪u.val,k.val⟫_ℝ) using 1
  ring

/-- Fubini over the sample factors the transform on any subset of time indices. -/
theorem noise_mgf (y : EuclideanSpace ℝ (Fin r)) (u : Direction d)
    (t : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1/2)
    (h : (t*‖y‖)^2 / (2*(r:ℝ)) ≤ θ*d) (s : Finset (Fin m)) :
    (∫ ω : Sample r d m, Real.exp (t * ∑ i ∈ s,
      ⟪y,(ω i).2.val⟫_ℝ * ⟪u.val,(ω i).1.val⟫_ℝ) ∂sampleLaw r d m) ≤
      (1 / √(1-2*θ)) ^ s.card := by
  let _ := spherical_probability r
  let _ := spherical_probability d
  let μ := (spherical d).prod (spherical r)
  let f (z : Direction d × Direction r) :=
    Real.exp (t * (⟪y,z.2.val⟫_ℝ * ⟪u.val,z.1.val⟫_ℝ))
  let g (i : Fin m) (z : Direction d × Direction r) := if i ∈ s then f z else 1
  have eq (ω : Sample r d m) : Real.exp (t * ∑ i ∈ s,
      ⟪y,(ω i).2.val⟫_ℝ * ⟪u.val,(ω i).1.val⟫_ℝ) = ∏ i, g i (ω i) := by
    rw [Finset.mul_sum, Real.exp_sum]
    simp [g, f]
  simp_rw [eq]
  unfold sampleLaw
  rw [integral_fintype_prod_eq_prod g]
  have hi (i : Fin m) : (∫ z, g i z ∂μ) = if i ∈ s then (∫ z, f z ∂μ) else 1 := by
    by_cases hx : i ∈ s <;> simp [g,hx,μ]
  change (∏ i, ∫ z, g i z ∂μ) ≤ _
  simp_rw [hi]
  simp only [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.prod_const]
  exact pow_le_pow_left₀ (integral_nonneg (fun _ => (Real.exp_pos _).le))
    (product_mgf y u t hθ hθ' h) _

end CausalEraseGatesRaiseLinearAttentionRecall
