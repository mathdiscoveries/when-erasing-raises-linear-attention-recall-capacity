/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Interference
public import CausalEraseGatesRaiseLinearAttentionRecall.PairEstimate
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Positive semidefinite forms as mixtures of squared projections
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
open scoped InnerProductSpace RealInnerProductSpace
variable {q : ℕ} [NeZero q]
local notation "V" => EuclideanSpace ℝ (Fin q)

theorem unit_factor (y : V) : ∃ u : Direction q, ‖y‖ • u.val = y := by
  by_cases h : y = 0
  · refine ⟨⟨EuclideanSpace.single (0:Fin q) (1:ℝ),mem_sphere_zero_iff_norm.mpr
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin q) |>.1 _)⟩,by simp [h]⟩
  exact ⟨⟨NormedSpace.normalize y,mem_sphere_zero_iff_norm.mpr
    (NormedSpace.norm_normalize h)⟩,NormedSpace.norm_smul_normalize y⟩

theorem psd_expansion {B : Matrix (Fin q) (Fin q) ℝ} (hB : B.PosSemidef) :
    ∃ (m : ℕ) (w : Fin m → ℝ) (u : Fin m → Direction q),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = B.trace ∧
      ∀ x : V, dotProduct x (B.mulVec x) = ∑ i, w i * ⟪(u i).val,x⟫_ℝ^2 := by
  obtain ⟨m,f,rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hB
  let y (i : Fin m) : V := WithLp.toLp 2 (f i)
  choose u hu using fun i => unit_factor (y i)
  have hs (i : Fin m) : star (f i) = f i := by ext; simp
  refine ⟨m,fun i => ‖y i‖^2,u,fun _ => sq_nonneg _,?_,?_⟩
  · rw [trace_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hs,trace_vecMulVec]
    change ‖y i‖^2 = dotProduct (y i) (y i)
    rw [dot_real_inner,real_inner_self_eq_norm_sq]
  intro x
  rw [sum_mulVec,dotProduct_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hs,vecMulVec_mulVec,dotProduct_smul,dotProduct_comm x.ofLp]
  change dotProduct (y i) x * dotProduct (y i) x = _
  rw [dot_real_inner, ← sq, ← mul_pow, ← real_inner_smul_left,hu]

theorem mixture_mgf {m : ℕ} (u : Fin m → Direction q) {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1/2) :
    (∫ x : Direction q, Real.exp (θ*q*∑ i, w i*⟪(u i).val,x.val⟫_ℝ^2) ∂spherical q) ≤
      1 / √(1-2*θ) := by
  let f (i : Fin m) (x : Direction q) := θ*q*⟪(u i).val,x.val⟫_ℝ^2
  have hf (i : Fin m) : Continuous (f i) := by unfold f; fun_prop
  refine le_trans (b := ∫ x, ∑ i, w i * Real.exp (f i x) ∂spherical q)
    (integral_mono (sphere_integrable (by fun_prop)) (sphere_integrable (by fun_prop)) ?_) ?_
  · intro x
    have h := convexOn_exp.map_sum_le (fun i _ => hw i) ht
      (fun i _ => Set.mem_univ (f i x))
    simpa only [smul_eq_mul, f, Finset.mul_sum, mul_left_comm (θ*q)] using h
  rw [integral_finsetSum _ (fun _ _ => sphere_integrable (by fun_prop))]
  simp_rw [integral_const_mul]
  refine le_trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (square_projection_mgf (u i) hθ hθ') (hw i)) ?_
  rw [← Finset.sum_mul, ht,one_mul]

end CausalEraseGatesRaiseLinearAttentionRecall
