/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.InitialCorrection

/-!
# Signed sums of the two families of repair matrices
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d B : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Mat" => Matrix (Fin r) (Fin d) ℝ

theorem combine_norm (U : Fin B → Fin B → E) (V : Fin B → E) {c : ℝ}
    (hu : ∀ a b, ‖U a b‖ ≤ c) (hv : ∀ a, ‖V a‖ ≤ c) :
    ‖(2:ℝ) • (∑ a, ∑ b, U a b) - (2:ℝ) • (∑ a, V a)‖ ≤ 2*((B:ℝ)^2+B)*c := by
  have h₁ : ‖∑ a, ∑ b, U a b‖ ≤ (B:ℝ)^2*c := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun a _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => hu a b)) ?_
    simp [sq,mul_assoc]
  have h₂ : ‖∑ a, V a‖ ≤ (B:ℝ)*c := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun a _ => hv a) ?_
    simp
  apply (norm_sub_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  linarith

variable (U : Fin B → Fin B → Matrix (Fin r) (Fin d) ℝ) (V : Fin B → Matrix (Fin r) (Fin d) ℝ) {c : ℝ}
local notation "G" => ((2:ℝ) • (∑ a, ∑ b, U a b) - (2:ℝ) • (∑ a, V a))

theorem combine_map (f : Mat →ₗ[ℝ] E) (hu : ∀ a b, ‖f (U a b)‖ ≤ c)
    (hv : ∀ a, ‖f (V a)‖ ≤ c) : ‖f G‖ ≤ 2*((B:ℝ)^2+B)*c := by
  simp only [map_sub,map_smul,map_sum]
  exact combine_norm (fun a b => f (U a b)) (fun a => f (V a)) hu hv

theorem combine_score (k : Direction d) (v : Direction r)
    (u : Fin B → Fin B → ℝ) (w : Fin B → ℝ)
    (hu : ∀ a b, |⟪v.val,(U a b).toEuclideanLin k.val⟫_ℝ - u a b| ≤ c)
    (hv : ∀ a, |⟪v.val,(V a).toEuclideanLin k.val⟫_ℝ - w a| ≤ c) :
    |⟪v.val,(G).toEuclideanLin k.val⟫_ℝ - (2*(∑ a, ∑ b, u a b) - 2*(∑ a, w a))| ≤
      2*((B:ℝ)^2+B)*c := by
  have h := combine_norm (fun a b => ⟪v.val,(U a b).toEuclideanLin k.val⟫_ℝ - u a b)
    (fun a => ⟪v.val,(V a).toEuclideanLin k.val⟫_ℝ - w a) hu hv
  simp only [map_sub,map_smul,map_sum,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.sum_apply,inner_sub_right,real_inner_smul_right,inner_sum]
  simp only [Real.norm_eq_abs,Finset.sum_sub_distrib,smul_eq_mul] at h
  convert h using 2
  ring

theorem combine_frobenius
    (hu : ∀ a b, √(((U a b)ᵀ * U a b).trace) ≤ c)
    (hv : ∀ a, √(((V a)ᵀ * V a).trace) ≤ c) :
    √((Gᵀ * G).trace) ≤ 2*((B:ℝ)^2+B)*c := by
  let L : Matrix (Fin r) (Fin d) ℝ →ₗ[ℝ] PiLp 2 (fun _ : Fin r => EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun M => WithLp.toLp 2 fun i => WithLp.toLp 2 (M i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let F := L
  have hF (M) : ‖F M‖ = √((Mᵀ*M).trace) := by
    rw [PiLp.norm_eq_of_L2]
    congr 1
    change (∑ i, ‖(WithLp.toLp 2 (M i) : EuclideanSpace ℝ (Fin d))‖ ^ 2) = _
    simp only [PiLp.norm_sq_eq_of_L2,trace,diag_apply,mul_apply,transpose_apply,
      Real.norm_eq_abs,sq_abs]
    rw [Finset.sum_comm]
    simp [sq]
  simp only [← hF] at hu hv ⊢
  exact combine_map U V F hu hv

theorem combine_image (k : Direction d)
    (hu : ∀ a b, ‖(U a b).toEuclideanLin k.val‖ ≤ c)
    (hv : ∀ a, ‖(V a).toEuclideanLin k.val‖ ≤ c) :
    ‖(G).toEuclideanLin k.val‖ ≤ 2*((B:ℝ)^2+B)*c := by
  simp only [map_sub,map_smul,map_sum,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.sum_apply]
  exact combine_norm (fun a b => (U a b).toEuclideanLin k.val)
    (fun a => (V a).toEuclideanLin k.val) hu hv

theorem combine_adjoint (v : Direction r)
    (hu : ∀ a b, ‖(U a b)ᵀ.toEuclideanLin v.val‖ ≤ c)
    (hv : ∀ a, ‖(V a)ᵀ.toEuclideanLin v.val‖ ≤ c) :
    ‖(Gᵀ).toEuclideanLin v.val‖ ≤ 2*((B:ℝ)^2+B)*c := by
  simp only [transpose_sub,transpose_smul,transpose_sum]
  exact combine_image (fun a b => (U a b)ᵀ) (fun a => (V a)ᵀ) v hu hv

end CausalEraseGatesRaiseLinearAttentionRecall
