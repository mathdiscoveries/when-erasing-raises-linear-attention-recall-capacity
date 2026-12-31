/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.FlatEvent
public import Mathlib.Analysis.Matrix.Normed

/-!
# Pairing a score vector with a flat coefficient vector
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open scoped InnerProductSpace RealInnerProductSpace Matrix.Norms.Frobenius
open Matrix
variable {r d m l : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin r)
local notation "K" => EuclideanSpace ℝ (Fin d)

theorem score_dual (y : Fin m → Direction d) (x : Fin m → Direction r)
    (X : EuclideanSpace ℝ (Fin l) →L[ℝ] V)
    (W : PiLp 2 (fun _ : Fin l => K)) (a : Fin m → ℝ) :
    ∑ i, a i * (∑ b, ⟪X (EuclideanSpace.basisFun (Fin l) ℝ b),(x i).val⟫_ℝ *
      ⟪W b,(y i).val⟫_ℝ) = ⟪W,flatRows y x X a⟫_ℝ := by
  rw [PiLp.inner_apply]
  simp only [flatRows,LinearMap.coe_mk,AddHom.coe_mk,WithLp.ofLp_toLp,inner_sum,
    real_inner_smul_right,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

theorem full_dual (y : Fin m → Direction d) (x : Fin m → Direction r)
    (S : Matrix (Fin r) (Fin d) ℝ) (a : Fin m → ℝ) :
    ∑ i, a i * ((x i).val ⬝ᵥ (S *ᵥ (y i).val)) ≤
    ‖S‖ * ‖flatRows y x (ContinuousLinearMap.id ℝ V) a‖ := by
  let W : PiLp 2 (fun _ : Fin r => K) := WithLp.toLp 2 fun b => WithLp.toLp 2 (S b)
  have hw : ‖W‖ = ‖S‖ := by
    rw [PiLp.norm_eq_of_L2,Matrix.frobenius_norm_def,Real.sqrt_eq_rpow]
    simp [W,PiLp.norm_sq_eq_of_L2]
  rw [← hw]
  refine le_trans (b := ⟪W,flatRows y x (ContinuousLinearMap.id ℝ V) a⟫_ℝ)
    (le_of_eq ?_) (real_inner_le_norm _ _)
  rw [← score_dual]
  simp [W,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,mulVec,
    EuclideanSpace.single,Pi.single_apply,mul_comm]

theorem flat_dual {T η κ : ℝ} {y : Fin m → Direction d} {x : Fin m → Direction r}
    (h : (y,x) ∉ flatFailure r d m T η κ) (S : Matrix (Fin r) (Fin d) ℝ)
    (a : FlatCoefficients m T) :
    ∑ i, a.val i * ((x i).val ⬝ᵥ (S *ᵥ (y i).val)) ≤ ‖S‖ * √(1+η) :=
  (full_dual y x S a.val).trans (mul_le_mul_of_nonneg_left
    (le_of_not_gt fun ha => h (.inl ⟨a,ha⟩)) (norm_nonneg _))

theorem residual_dual {T η κ : ℝ} {y : Fin m → Direction d} {x : Fin m → Direction r}
    (h : (y,x) ∉ flatFailure r d m T η κ)
    (hl : (l:ℝ) ≤ κ*(min r d:ℕ)) (R : Matrix (Fin r) (Fin d) ℝ)
    {X : EuclideanSpace ℝ (Fin l) →L[ℝ] V} (hX : ‖X‖ ≤ 1)
    (W : PiLp 2 (fun _ : Fin l => K)) {β : Fin m → ℝ}
    (hβ : ∀ i, β i = (x i).val ⬝ᵥ (R *ᵥ (y i).val) +
      ∑ b, ⟪X (EuclideanSpace.basisFun (Fin l) ℝ b),(x i).val⟫_ℝ *
        ⟪W b,(y i).val⟫_ℝ)
    (a : FlatCoefficients m T) :
    ∑ i, a.val i * β i ≤ ‖R‖ * √(1+η) + ‖W‖ * η := by
  simp_rw [hβ,mul_add,Finset.sum_add_distrib]
  refine add_le_add (flat_dual h R a) ?_
  rw [score_dual]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (le_of_not_gt fun ha => h (.inr ⟨l,hl,X,hX,a,ha⟩)) (norm_nonneg _))

end CausalEraseGatesRaiseLinearAttentionRecall
