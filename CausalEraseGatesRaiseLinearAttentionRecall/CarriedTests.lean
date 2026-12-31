/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.CarriedMean

/-!
# Readouts of the new writes propagated through the erase epoch
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
variable {ι : Type} [Fintype ι] {r d : ℕ}
    (k : ι → EuclideanSpace ℝ (Fin d)) (x : ι → Direction r)

theorem carried_row (v : Direction r) :
    ((∑ i, vecMulVec (x i).val (k i).ofLp)ᵀ).toEuclideanLin v.val = ∑ i, ⟪v.val,(x i).val⟫_ℝ • k i := by
  rw [Matrix.transpose_sum,map_sum,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  ext j
  simp [transpose_vecMulVec,vecMulVec_mulVec,EuclideanSpace.inner_eq_star_dotProduct,mul_comm]

/-- Subtract the intended contribution of the key being tested before
estimating the error from all the fresh writes. -/
theorem carried_column (z : Direction d) (c : ι → ℝ) :
    ((∑ i, vecMulVec (x i).val (k i).ofLp)).toEuclideanLin z.val - ∑ i, c i • (x i).val =
      ∑ i, (⟪z.val,k i⟫_ℝ - c i) • (x i).val := by
  rw [map_sum,LinearMap.sum_apply,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [sub_smul]
  congr 1
  ext j
  simp [vecMulVec_mulVec,EuclideanSpace.inner_eq_star_dotProduct,mul_comm]

theorem carried_score (z : Direction d) (c : ι → ℝ) (v : Direction r) :
    ⟪v.val,((∑ i, vecMulVec (x i).val (k i).ofLp)).toEuclideanLin z.val - ∑ i, c i • (x i).val⟫_ℝ =
      ∑ i, ⟪v.val,(x i).val⟫_ℝ • (⟪z.val,k i⟫_ℝ - c i) := by
  rw [carried_column k x z c,inner_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_right,smul_eq_mul,mul_comm]
end CausalEraseGatesRaiseLinearAttentionRecall
