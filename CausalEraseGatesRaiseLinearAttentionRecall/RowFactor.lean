/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.ProductChange
public import CausalEraseGatesRaiseLinearAttentionRecall.ProductSection

/-!
# Testing the erase product on a row of the old memory
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace RealInnerProductSpace
variable {r d T : ℕ}

theorem factor_cost_norm [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) (hf : √((Hᵀ*H).trace) ≤ 1/2)
    {β : ℝ} (hb : β ∈ Set.Icc (0:ℝ) 1) (hT : 0 < T) :
    let A := (1-β/d) • cfc (fun x : ℝ => (1-x)^((1:ℝ)/T)) H
    let D := 1-A
    √((Dᵀ*D).trace) ≤ 3*√d := by
  intro A D
  have h := suffix_norm (1 : Matrix (Fin d) (Fin d) ℝ) hH hf hb hT (q := 1) hT
  have hi : ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ = √d := by simp [frobenius_trace]
  dsimp only at h
  rw [pow_one,Matrix.one_mul,hi] at h
  rw [← frobenius_trace]
  exact (norm_sub_le 1 A).trans ((add_le_add hi.le h).trans_eq (by ring))

theorem test_row_norm (u : EuclideanSpace ℝ (Fin d)) :
    let M := replicateRow (Fin 1) u.ofLp
    √((Mᵀ*M).trace) = ‖u‖ := by
  have h := row_energy u.ofLp 1
  simp only [Matrix.mul_one,vecMul_one,dot_real_inner,real_inner_self_eq_norm_sq] at h
  dsimp only
  rw [h,Real.sqrt_sq (norm_nonneg _)]

theorem test_row_action (u : EuclideanSpace ℝ (Fin d)) (P : Matrix (Fin d) (Fin d) ℝ)
    (x : Direction d) :
    ((replicateRow (Fin 1) u.ofLp * P).toEuclideanLin x.val) 0 =
      ⟪u,P.toEuclideanLin x.val⟫_ℝ := by
  rw [euclidean_mul,← dot_real_inner]
  rfl

/-- The vector test of the product concentration estimate gives the
old score with both the exact shrinkage and the designed correction. -/
theorem test_row_error (S : Matrix (Fin r) (Fin d) ℝ)
    (P H : Matrix (Fin d) (Fin d) ℝ) (v : Direction r) (x : Direction d) (c : ℝ) :
    let M := replicateRow (Fin 1) ((Sᵀ).toEuclideanLin v.val).ofLp
    |⟪v.val,(S*P).toEuclideanLin x.val⟫_ℝ - c*(⟪v.val,S.toEuclideanLin x.val⟫_ℝ -
      ⟪v.val,(S*H).toEuclideanLin x.val⟫_ℝ)| ≤
      ‖(M*P - M*(c • (1-H))).toEuclideanLin x.val‖ := by
  intro M
  have hi : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x.val = x.val := by simp
  apply le_trans _ (PiLp.norm_apply_le _ (0 : Fin 1))
  unfold M
  rw [Real.norm_eq_abs,map_sub,LinearMap.sub_apply,PiLp.sub_apply,test_row_action,
    test_row_action,map_smul,LinearMap.smul_apply,map_sub,LinearMap.sub_apply,hi,
    real_inner_smul_right,inner_sub_right,← conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint,LinearMap.adjoint_inner_left,
    LinearMap.adjoint_inner_left,LinearMap.adjoint_inner_left,euclidean_mul,euclidean_mul]
end CausalEraseGatesRaiseLinearAttentionRecall
