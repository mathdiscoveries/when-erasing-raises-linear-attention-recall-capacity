/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Rotation
public import CausalEraseGatesRaiseLinearAttentionRecall.PSDTail

/-!
# Differentiating a tilted quadratic form under spherical rotations
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
variable {q : ℕ} [NeZero q]
local notation "W" => Fin q → ℝ

/-- Integration by parts along rotations. The derivative is specified on coordinate paths. -/
theorem stationary (i j : Fin q) (F : W → ℝ) (G : W → W → ℝ)
    (hf : Continuous F) (hg : Continuous (fun z : W × W => G z.1 z.2))
    (h : ∀ (u : ℝ → W) (v : W) (t : ℝ), (∀ k, HasDerivAt (fun s => u s k) (v k) t) →
      HasDerivAt (fun s => F (u s)) (G (u t) v) t) :
    (∫ x : Direction q, G x.val ((2*x.val i) • Pi.single j 1 - (2*x.val j) • Pi.single i 1)
      ∂spherical q) = 0 := by
  by_cases hij : i = j
  · subst j
    have hz (x : W) : G x 0 = 0 :=
      (h (fun _ => x) 0 0 (fun k => hasDerivAt_const _ _)).unique (hasDerivAt_const _ _)
    simp [hz]
  obtain ⟨U,D,hU,hu,hd,hder,h0,h1⟩ := plane_path hij
  let f (t : ℝ) (x : Direction q) := F (U t x.val)
  let g (t : ℝ) (x : Direction q) := G (U t x.val) (D t x.val)
  have H := sphere_deriv (F := f) (D := g)
    (fun t => hf.comp (hu.comp (continuous_const.prodMk continuous_subtype_val)))
    (hg.comp ((hu.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).prodMk
      (hd.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))))
    (fun x t => h (fun s => U s x.val) _ t (hder _ _))
  have he : (fun t => ∫ x, f t x ∂spherical q) =
      fun _ => ∫ x : Direction q, F x.val ∂spherical q := by
    ext t
    obtain ⟨R,hR⟩ := hU t
    unfold f
    simp_rw [hR]
    exact integral_rotate R (fun x => F x) (by fun_prop)
  rw [he] at H
  simpa only [g,h0,h1] using H.unique (hasDerivAt_const _ _)

omit [NeZero q] in
theorem form_derivative (B : Matrix (Fin q) (Fin q) ℝ) (hB : Bᵀ = B)
    (i j : Fin q) (u : ℝ → W) (v : W) (t : ℝ)
    (h : ∀ k, HasDerivAt (fun s => u s k) (v k) t) :
    HasDerivAt (fun s => (B *ᵥ u s) i * u s j *
      Real.exp (((q:ℝ)*(u s ⬝ᵥ (B *ᵥ u s)) - B.trace)/4))
      (((B *ᵥ v) i * u t j + (B *ᵥ u t) i * v j +
        (B *ᵥ u t) i * u t j * ((q:ℝ)/2 * (v ⬝ᵥ (B *ᵥ u t)))) *
        Real.exp (((q:ℝ)*(u t ⬝ᵥ (B *ᵥ u t)) - B.trace)/4)) t := by
  have hd (k : Fin q) : HasDerivAt (fun s => (B *ᵥ u s) k) ((B *ᵥ v) k) t :=
    HasDerivAt.fun_sum (u := Finset.univ) (fun l _ => (h l).const_mul (B k l))
  have hx : HasDerivAt (fun s => u s ⬝ᵥ (B *ᵥ u s))
      (2 * (v ⬝ᵥ (B *ᵥ u t))) t := by
    have he : u t ⬝ᵥ (B *ᵥ v) = v ⬝ᵥ (B *ᵥ u t) := by
      rw [dotProduct_mulVec,show u t ᵥ* B = B *ᵥ u t by simpa only [hB] using vecMul_transpose B (u t),dotProduct_comm]
    rw [two_mul]
    conv => arg 2; rhs; rw [← he]
    simp only [dotProduct, ← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum (fun k _ => (h k).mul (hd k))
  have H := ((hd i).mul (h j)).mul ((((hx.const_mul (q:ℝ)).sub_const B.trace).div_const 4).exp)
  simp only [Pi.mul_apply] at H
  convert H using 1
  ring

end CausalEraseGatesRaiseLinearAttentionRecall
