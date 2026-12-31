/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.RowFactor

/-!
# Restoring the fresh writes in an erase epoch
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix
variable {r d : ℕ} (S W : Matrix (Fin r) (Fin d) ℝ) (P : Matrix (Fin d) (Fin d) ℝ)

open scoped Matrix.Norms.Frobenius in
theorem erase_total_frob {a E : ℝ}
    (h : √(((S*P-S)ᵀ*(S*P-S)).trace) ≤ E) (hw : √((Wᵀ*W).trace) ≤ a) :
    let Y := S*P + (4:ℝ) • W - S
    √((Yᵀ*Y).trace) ≤ E + 4*a := by
  dsimp only
  simp only [← frobenius_trace] at h hw ⊢
  rw [add_sub_right_comm]
  refine (norm_add_le _ _).trans (add_le_add h ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  gcongr

open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace

theorem operator_by_trace : ‖W‖ ≤ √((Wᵀ*W).trace) := by
  rw [l2_opNorm_def,trace_mul_comm]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  change ‖W.toEuclideanLin x‖ ≤ _
  have ht : 0 ≤ (W*Wᵀ).trace := by
    simp only [trace,diag_apply,Matrix.mul_apply,transpose_apply,← sq]
    positivity
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt ht,PiLp.norm_sq_eq_of_L2,trace,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (W i)
  have hi : W.toEuclideanLin x i = ⟪w,x⟫_ℝ := by rw [← dot_real_inner]; rfl
  rw [hi,Real.norm_eq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm w x) 2).trans_eq ?_
  rw [mul_pow,PiLp.norm_sq_eq_of_L2]
  simp [w,diag_apply,Matrix.mul_apply,sq]

theorem erase_total_operator {a : ℝ} (hp : ‖P‖ ≤ 1) (hw : √((Wᵀ*W).trace) ≤ a) :
    ‖S*P + (4:ℝ) • W‖ ≤ ‖S‖ + 4*a := by
  refine (norm_add_le _ _).trans (add_le_add ((l2_opNorm_mul _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hp)) ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  exact mul_le_mul_of_nonneg_left ((operator_by_trace W).trans hw) (by norm_num)

theorem erase_total_row {c : ℝ} (hp : ‖P‖ ≤ 1) (v : Direction r)
    (hw : ‖(Wᵀ).toEuclideanLin v.val‖ ≤ c) :
    ‖((S*P + (4:ℝ) • W)ᵀ).toEuclideanLin v.val‖ ≤ ‖(Sᵀ).toEuclideanLin v.val‖ + 4*c := by
  rw [transpose_add,transpose_smul,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply]
  refine (norm_add_le _ _).trans (add_le_add (product_row_bound S P hp v) ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  gcongr

theorem erase_total_column {e E : ℝ} (hp : ‖P-1‖ ≤ E) (k : Direction d)
    (y : EuclideanSpace ℝ (Fin r)) (hw : ‖W.toEuclideanLin k.val - y‖ ≤ e) :
    ‖(S*P + (4:ℝ) • W).toEuclideanLin k.val - S.toEuclideanLin k.val - (4:ℝ) • y‖ ≤
      ‖S‖ * E + 4*e := by
  rw [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,add_sub_right_comm,
    add_sub_assoc,← smul_sub]
  refine (norm_add_le _ _).trans (add_le_add ((product_column_change S P k).trans
    (mul_le_mul_of_nonneg_left hp (norm_nonneg _))) ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  gcongr

theorem erase_total_score {e f z : ℝ} (k : Direction d) (v : Direction r)
    (y : EuclideanSpace ℝ (Fin r))
    (hp : |⟪v.val,(S*P).toEuclideanLin k.val⟫_ℝ - z| ≤ e)
    (hw : |⟪v.val,W.toEuclideanLin k.val - y⟫_ℝ| ≤ f) :
    |⟪v.val,(S*P + (4:ℝ) • W).toEuclideanLin k.val⟫_ℝ - 4*⟪v.val,y⟫_ℝ - z| ≤ e + 4*f := by
  rw [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,inner_add_right,
    real_inner_smul_right]
  rw [inner_sub_right] at hw
  rw [abs_le] at hw hp ⊢
  constructor <;> linarith
end CausalEraseGatesRaiseLinearAttentionRecall
