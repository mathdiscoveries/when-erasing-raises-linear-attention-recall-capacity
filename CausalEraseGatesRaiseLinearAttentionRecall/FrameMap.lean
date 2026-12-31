/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.MatrixEnergy

/-!
# A contraction defined by an orthonormal frame and its orthogonal complement
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open scoped InnerProductSpace RealInnerProductSpace
variable {r q : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin r)
local notation "E" => EuclideanSpace ℝ (Fin q)

theorem frame_map {f : Fin q → V} (hf : Orthonormal ℝ f) :
    ∃ X : E →L[ℝ] V, ‖X‖ ≤ 1 ∧ ∀ i, X (EuclideanSpace.basisFun (Fin q) ℝ i) = f i := by
  let X : E →ₗ[ℝ] V :=
    { toFun := fun x => ∑ i, x i • f i
      map_add' := by intro x y; simp [add_smul,Finset.sum_add_distrib]
      map_smul' := by intro c x; simp [Finset.smul_sum,smul_smul] }
  refine ⟨X.toContinuousLinearMap,ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_,?_⟩
  · intro x
    rw [one_mul]
    change ‖∑ i, x i • f i‖ ≤ ‖x‖
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),← real_inner_self_eq_norm_sq,
      hf.inner_sum,PiLp.norm_sq_eq_of_L2]
    simp [sq]
  · intro i
    change (∑ j, EuclideanSpace.basisFun (Fin q) ℝ i j • f j) = f i
    simp [EuclideanSpace.single,ite_smul]

theorem frame_complement {f : Fin q → V} (hf : Orthonormal ℝ f) :
    ∃ P : V →ₗ[ℝ] V, (∀ v, P v = v - ∑ i, ⟪f i,v⟫_ℝ • f i) ∧
      (∀ v i, ⟪f i,P v⟫_ℝ = 0) ∧ ∀ v, ‖P v‖^2 ≤ ‖v‖^2 := by
  let P : V →ₗ[ℝ] V :=
    { toFun := fun v => v - ∑ i, ⟪f i,v⟫_ℝ • f i
      map_add' := by intro x y; simp [inner_add_right,add_smul,Finset.sum_add_distrib]; abel
      map_smul' := by intro c x; simp [smul_sub,real_inner_smul_right,Finset.smul_sum,smul_smul] }
  have he (v) : P v = v - ∑ i, ⟪f i,v⟫_ℝ • f i := rfl
  have ho (v i) : ⟪f i,P v⟫_ℝ = 0 := by
    rw [he,inner_sub_right,hf.inner_right_fintype,sub_self]
  refine ⟨P,he,ho,fun v => ?_⟩
  have h : ⟪v,P v⟫_ℝ = ‖P v‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv => rhs; lhs; rw [he]
    simp [inner_sub_left,sum_inner,real_inner_smul_left,ho]
  nlinarith [real_inner_le_norm v (P v),sq_nonneg (‖P v‖-‖v‖)]

end CausalEraseGatesRaiseLinearAttentionRecall
