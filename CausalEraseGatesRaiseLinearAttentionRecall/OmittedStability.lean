/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.ProjectedRows

/-!
# Transfer from omitted to full projected values
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d : ℕ} {S M : Matrix (Fin r) (Fin d) ℝ} {w W H L U a s : ℝ}
   (v : Direction r) (k : EuclideanSpace ℝ (Fin d))
   (he : S = M + w • vecMulVec v.val k.ofLp)
   (hk : ‖k‖ ≤ 1) (hw : |w| ≤ W)
local notation "F" => (fun (X : Matrix (Fin r) (Fin d) ℝ) => Matrix.trace (Matrix.transpose X * X))

include he hk hw in
theorem omitted_floor [NeZero d] (hs : 0 ≤ s) (hW : W ≤ L)
    (hL : L ≤ √(F S)) (hU : √(F S) ≤ U) (hH : ‖S‖ ≤ H)
    (ha : (√a + W)^2 ≤ (L-W)^2/r - s*((H+W)*(U+W))/r)
    (hv : F M / r - s*(‖M‖*√(F M))/r ≤ ‖(Mᵀ).toEuclideanLin v.val‖^2) :
    a ≤ ‖(Sᵀ).toEuclideanLin v.val‖^2 := by
  refine projected_floor (restore_self v k he) hk hw (ha.trans (le_trans ?_ hv))
  have hf := abs_le.mp (omit_frob v k he hk hw)
  have h₁ : L-W ≤ √(F M) := by linarith
  have h₂ : √(F M) ≤ U+W := by linarith
  have h₃ : ‖M‖ ≤ H+W := (omit_operator v k he hk hw).trans (by gcongr)
  have h₄ : (L-W)^2 ≤ F M := by
    have ht : 0 ≤ F M := by
      simp only [trace,diag_apply,mul_apply,transpose_apply,← sq]
      positivity
    exact (pow_le_pow_left₀ (sub_nonneg.mpr hW) h₁ 2).trans_eq (Real.sq_sqrt ht)
  have h₅ := mul_le_mul h₃ h₂ (Real.sqrt_nonneg _) ((norm_nonneg _).trans h₃)
  gcongr

include he hk hw in
theorem omitted_pair [NeZero d] (t : Direction r) {R C A B : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hH : ‖S‖ ≤ H) (hv : ‖(Sᵀ).toEuclideanLin v.val‖ ≤ C)
    (ht : ‖(Sᵀ).toEuclideanLin t.val‖ ≤ C)
    (hr : |⟪v.val,t.val⟫_ℝ| ≤ R)
    (hx : |⟪(Mᵀ).toEuclideanLin t.val,(Mᵀ).toEuclideanLin v.val⟫_ℝ| ≤
      B*(‖M‖*‖(Mᵀ).toEuclideanLin t.val‖))
    (hy : |⟪k,(Mᵀ).toEuclideanLin t.val⟫_ℝ| ≤ A*‖(Mᵀ).toEuclideanLin t.val‖) :
    |⟪(Sᵀ).toEuclideanLin v.val,(Sᵀ).toEuclideanLin t.val⟫_ℝ| ≤
      B*((H+W)*(C+W*R)) + W*(A*(C+W*R)) + W*R*C := by
  have h₁ := (omit_operator v k he hk hw).trans (add_le_add hH (le_refl W))
  have h₂ := (omit_row v k he hk hw t hr).trans (add_le_add ht (le_refl (W*R)))
  refine projected_pair (restore_self v k he) (restore_row v k he t) hk hw hr
    (hy.trans (mul_le_mul_of_nonneg_left h₂ ha)) hv ?_
  rw [real_inner_comm]
  exact hx.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)) hb)
end CausalEraseGatesRaiseLinearAttentionRecall
