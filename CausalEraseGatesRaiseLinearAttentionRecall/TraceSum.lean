/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.TraceIdentity

/-!
# Trace identity for the exponential tilt of a symmetric matrix
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
variable {q : ℕ} [NeZero q]
local notation "W" => Fin q → ℝ

theorem tilted_trace (B : Matrix (Fin q) (Fin q) ℝ) (hB : Bᵀ = B) :
    (∫ x : Direction q, (2*((q:ℝ)*(x.val ⬝ᵥ (B *ᵥ x.val)) - B.trace) +
      q*((x.val ⬝ᵥ (B *ᵥ x.val))^2 - (B *ᵥ x.val) ⬝ᵥ (B *ᵥ x.val))) *
      Real.exp (((q:ℝ)*(x.val ⬝ᵥ (B *ᵥ x.val)) - B.trace)/4) ∂spherical q) = 0 := by
  let f (x : W) := Real.exp (((q:ℝ)*(x ⬝ᵥ (B *ᵥ x)) - B.trace)/4)
  let g (i j : Fin q) (x v : W) :=
    ((B *ᵥ v) i * x j + (B *ᵥ x) i * v j +
      (B *ᵥ x) i * x j * ((q:ℝ)/2 * (v ⬝ᵥ (B *ᵥ x)))) * f x
  let a (i j : Fin q) (x : Direction q) :=
    g i j x.val ((2*x.val i) • Pi.single j 1 - (2*x.val j) • Pi.single i 1)
  have hg (i j : Fin q) : Continuous (fun z : W × W => g i j z.1 z.2) := by
    simp only [g,f,mulVec,dotProduct]
    fun_prop
  have ha (i j : Fin q) : Continuous (a i j) := by
    exact (hg i j).comp (show Continuous (fun x : Direction q =>
      (x.val.ofLp,(2*x.val i) • Pi.single j (1:ℝ) - (2*x.val j) • Pi.single i (1:ℝ))) by fun_prop)
  have hz (i j : Fin q) : (∫ x, a i j x ∂spherical q) = 0 := by
    exact stationary i j (fun x => (B *ᵥ x) i * x j * f x) (g i j)
      (by simp only [f,mulVec,dotProduct]; fun_prop) (hg i j) (form_derivative B hB i j)
  have hs (x : Direction q) : (∑ i, ∑ j, a i j x) =
      (2*((q:ℝ)*(x.val ⬝ᵥ (B *ᵥ x.val)) - B.trace) +
      q*((x.val ⬝ᵥ (B *ᵥ x.val))^2 - (B *ᵥ x.val) ⬝ᵥ (B *ᵥ x.val))) * f x.val := by
    simp only [a,g,← Finset.sum_mul]
    simp_rw [row_derivatives B _ _ (unit_dot x)]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_sub_distrib,
      Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,sq]
    rfl
  change (∫ x : Direction q, _ * f x.val ∂spherical q) = 0
  simp_rw [← hs]
  rw [integral_finsetSum _ (fun _ _ => sphere_integrable (by fun_prop))]
  exact Finset.sum_eq_zero fun i _ => by
    rw [integral_finsetSum _ (fun j _ => sphere_integrable (ha i j))]
    exact Finset.sum_eq_zero fun j _ => hz i j

end CausalEraseGatesRaiseLinearAttentionRecall
