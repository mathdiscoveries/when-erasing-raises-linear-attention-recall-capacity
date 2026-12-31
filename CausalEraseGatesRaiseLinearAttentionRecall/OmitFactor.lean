/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Displacement

/-!
# Fresh-key readouts by omission of one erase
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {d r : ℕ} {a b B E : ℝ}

theorem euclidean_mul {n : ℕ} (M : Matrix (Fin r) (Fin n) ℝ) (P : Matrix (Fin n) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (M*P).toEuclideanLin x = M.toEuclideanLin (P.toEuclideanLin x) := by
  ext i
  simp

/-- Isolate the erase driven by the tested key from the rest of the product. -/
theorem omit_factor (L R : Matrix (Fin d) (Fin d) ℝ) (x : Direction d) (b : ℝ) :
    (L*(1-b • vecMulVec x.val x.val)*R).toEuclideanLin x.val =
      (L*R).toEuclideanLin x.val -
        (b*⟪x.val,R.toEuclideanLin x.val⟫_ℝ) • L.toEuclideanLin x.val := by
  have he : (1-b • vecMulVec x.val x.val).toEuclideanLin (R.toEuclideanLin x.val) =
      R.toEuclideanLin x.val - (b*⟪x.val,R.toEuclideanLin x.val⟫_ℝ) • x.val := by
    ext i
    simp [-Matrix.mulVec_mulVec,vecMulVec_mulVec,EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm x.val,mul_comm,mul_assoc]
  rw [euclidean_mul,euclidean_mul,he,map_sub,map_smul,euclidean_mul]

theorem factor_cost (R : Matrix (Fin d) (Fin d) ℝ) (x : Direction d)
    (h : ‖R‖ ≤ 1) (hb : b ∈ Set.Icc (0:ℝ) B) :
    |b*⟪x.val,R.toEuclideanLin x.val⟫_ℝ| ≤ B := by
  rw [abs_mul,abs_of_nonneg hb.1]
  refine (mul_le_of_le_one_right hb.1 ((abs_real_inner_le_norm _ _).trans ?_)).trans hb.2
  rw [mem_sphere_zero_iff_norm.mp x.property,one_mul]
  exact contraction_unit R h x

theorem factor_test (P : Matrix (Fin d) (Fin d) ℝ) (u : EuclideanSpace ℝ (Fin d))
    (x : Direction d) (h : ‖P‖ ≤ E) (ha : 0 ≤ a)
    (ht : |⟪(Pᵀ).toEuclideanLin u,x.val⟫_ℝ| ≤ a*‖(Pᵀ).toEuclideanLin u‖) :
    |⟪u,P.toEuclideanLin x.val⟫_ℝ| ≤ a*(E*‖u‖) := by
  have hp := l2_opNorm_mulVec Pᵀ u
  rw [transpose_norm] at hp
  have hh := ht.trans (mul_le_mul_of_nonneg_left
    (hp.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))) ha)
  rwa [← conjTranspose_eq_transpose_of_trivial,Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_left] at hh

/-- Use the fresh key twice, against the prefix and against the
displacement obtained by omitting its own erase. -/
theorem omitted_score (L R : Matrix (Fin d) (Fin d) ℝ) (x : Direction d)
    (u : EuclideanSpace ℝ (Fin d)) (hl : ‖L‖ ≤ 1) (hr : ‖R‖ ≤ 1)
    (he : ‖L*R-1‖ ≤ E) (ha : 0 ≤ a) (hb : b ∈ Set.Icc (0:ℝ) B)
    (ht : ∀ P ∈ ({L,L*R-1} : Set (Matrix (Fin d) (Fin d) ℝ)),
      |⟪(Pᵀ).toEuclideanLin u,x.val⟫_ℝ| ≤ a*‖(Pᵀ).toEuclideanLin u‖) :
    |⟪u,(L*(1-b • vecMulVec x.val x.val)*R).toEuclideanLin x.val⟫_ℝ - ⟪u,x.val⟫_ℝ| ≤
      a*(E*‖u‖) + B*(a*‖u‖) := by
  have h₁ := factor_test L u x hl ha (ht L (by simp))
  have h₂ := factor_test (L*R-1) u x he ha (ht _ (by simp))
  have h₃ : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x.val = x.val := by simp
  rw [map_sub,LinearMap.sub_apply,h₃,inner_sub_right] at h₂
  rw [one_mul] at h₁
  rw [omit_factor,inner_sub_right,real_inner_smul_right,sub_right_comm]
  refine (abs_sub _ _).trans (add_le_add h₂ ?_)
  rw [abs_mul]
  exact mul_le_mul (factor_cost R x hr hb) h₁ (abs_nonneg _) (hb.1.trans hb.2)
end CausalEraseGatesRaiseLinearAttentionRecall
