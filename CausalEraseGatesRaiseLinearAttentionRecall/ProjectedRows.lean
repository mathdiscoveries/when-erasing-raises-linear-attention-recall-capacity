/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.ProjectedPair
public import CausalEraseGatesRaiseLinearAttentionRecall.SparseFrobenius
public import CausalEraseGatesRaiseLinearAttentionRecall.NormBounds
public import CausalEraseGatesRaiseLinearAttentionRecall.PSD

/-!
# Changes in the row and matrix norms when a write is omitted
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix
open scoped InnerProductSpace RealInnerProductSpace
variable {r d : ℕ} {S M : Matrix (Fin r) (Fin d) ℝ} {w W : ℝ}
   (v : Direction r) (k : EuclideanSpace ℝ (Fin d))
   (he : S = M + w • vecMulVec v.val k.ofLp)
   (hk : ‖k‖ ≤ 1) (hw : |w| ≤ W)

include he in
theorem restore_row (t : Direction r) :
    (Sᵀ).toEuclideanLin t.val = (Mᵀ).toEuclideanLin t.val +
      (w*⟪v.val,t.val⟫_ℝ) • k := by
  rw [he,transpose_add,transpose_smul,transpose_vecMulVec,map_add,LinearMap.add_apply,
    map_smul,LinearMap.smul_apply,mul_smul]
  congr 2
  ext i
  simp [vecMulVec_mulVec,dot_real_inner,mul_comm]

include he in
theorem restore_self :
    (Sᵀ).toEuclideanLin v.val = (Mᵀ).toEuclideanLin v.val + w • k := by
  rw [restore_row v k he,real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp v.property,
    one_pow,mul_one]

include he hk hw in
theorem omit_row (t : Direction r) {R : ℝ} (hr : |⟪v.val,t.val⟫_ℝ| ≤ R) :
    ‖(Mᵀ).toEuclideanLin t.val‖ ≤ ‖(Sᵀ).toEuclideanLin t.val‖ + W*R := by
  have h := congrArg (fun z => z - (w*⟪v.val,t.val⟫_ℝ) • k) (restore_row v k he t)
  simp only [add_sub_cancel_right] at h
  rw [← h]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_mul]
  exact (mul_le_of_le_one_right (by positivity) hk).trans
    (mul_le_mul hw hr (abs_nonneg _) ((abs_nonneg _).trans hw))

include he hk hw in
open scoped Matrix.Norms.Frobenius in
theorem omit_frob :
    |√((Sᵀ*S).trace) - √((Mᵀ*M).trace)| ≤ W := by
  rw [← frobenius_trace,← frobenius_trace]
  refine (abs_norm_sub_norm_le S M).trans ?_
  rw [he,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,frobenius_trace,sparse_rank_norm]
  exact (mul_le_of_le_one_right (abs_nonneg _) hk).trans hw

include he hk hw in
open scoped Matrix.Norms.L2Operator in
theorem omit_operator [NeZero d] : ‖M‖ ≤ ‖S‖ + W := by
  have h : S - w • vecMulVec v.val k.ofLp = M := by rw [he,add_sub_cancel_right]
  rw [← h]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  obtain ⟨z,hz⟩ := unit_factor k
  have heq : vecMulVec v.val k.ofLp = ‖k‖ • vecMulVec v.val z.val := by
    have h' := congrArg (fun x : EuclideanSpace ℝ (Fin d) => vecMulVec v.val x.ofLp) hz
    simpa [vecMulVec_smul] using h'.symm
  rw [heq,norm_smul,norm_smul,Real.norm_eq_abs,norm_norm]
  exact (mul_le_of_le_one_right (abs_nonneg _) ((mul_le_of_le_one_right
    (norm_nonneg _) (rank_norm _ _)).trans hk)).trans hw
end CausalEraseGatesRaiseLinearAttentionRecall
