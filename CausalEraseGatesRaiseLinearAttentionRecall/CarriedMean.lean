/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.RankMean
public import CausalEraseGatesRaiseLinearAttentionRecall.SparseFrobenius

/-!
# Centering the contributions of fresh values in an erase epoch
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {ι E : Type} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {r d : ℕ} [NeZero r]

theorem carried_mean (k : EuclideanSpace ℝ (Fin d)) :
    (∫ v : Direction r, vecMulVec v.val k.ofLp ∂spherical r) = 0 := by
  let _ := spherical_probability r
  have hc : Continuous (fun v : Direction r => vecMulVec v.val k.ofLp) := by
    apply continuous_matrix
    intro i j
    simp only [vecMulVec_apply]
    fun_prop
  have hi := hc.integrable_of_hasCompactSupport (μ := spherical r)
    (HasCompactSupport.of_compactSpace _)
  ext i j
  rw [matrix_entry hi]
  simp only [vecMulVec_apply,Matrix.zero_apply,integral_mul_const,coordinate_mean,zero_mul]

omit [NeZero r] in
theorem carried_projection_mean (y : Direction r) (z : E) :
    (∫ v : Direction r, ⟪y.val,v.val⟫_ℝ • z ∂spherical r) = 0 := by
  have h := integral_rotate (q := r) (LinearIsometryEquiv.neg ℝ)
    (fun x => ⟪y.val,x⟫_ℝ) (by fun_prop)
  have hn (x : EuclideanSpace ℝ (Fin r)) : LinearIsometryEquiv.neg ℝ x = -x := rfl
  simp_rw [hn,inner_neg_right,integral_neg] at h
  rw [integral_smul_const,show (∫ v : Direction r, ⟪y.val,v.val⟫_ℝ ∂spherical r) = 0 by linarith,
    zero_smul]

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem carried_support (X : ι → Direction r → E) :
    (∑ i, (spherical r).real {t | X i t ≠ 0}) ≤ Fintype.card ι := by
  let _ := spherical_probability r
  exact (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    (show (spherical r).real {t | X i t ≠ 0} ≤ 1 from measureReal_le_one)).trans_eq
      (by simp)
end CausalEraseGatesRaiseLinearAttentionRecall
