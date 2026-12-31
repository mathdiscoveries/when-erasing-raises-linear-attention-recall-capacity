/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.TraceDifference
public import CausalEraseGatesRaiseLinearAttentionRecall.TraceOrder

/-!
# Compensation for the observed variance in an exchangeable pair
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {A B X Y P : Matrix ι ι ℝ}

theorem compensated_estimate (hx : X.IsHermitian) (hy : Y.IsHermitian)
    (hs : ‖X‖ ≤ 1/32) (ht : ‖Y‖ ≤ 1/32) (hp : 0 ≤ P) :
    ((((X + (16:ℝ) • X^2) - (Y + (16:ℝ) • Y^2))^2 + (X-Y)^2) * P).trace ≤
      8 * ((X^2 * P).trace + (Y^2 * P).trace) := by
  have he {Z : Matrix ι ι ℝ} (hz : Z.IsHermitian) :
      (Z + (16:ℝ) • Z^2).IsHermitian := by
    apply hz.add
    rw [IsHermitian,conjTranspose_smul,star_trivial,conjTranspose_pow,hz.eq]
  have h := trace_square_sub (he hx) (he hy) hp
  have h₁ := trace_order (compensated_square hx hs) hp
  have h₂ := trace_order (compensated_square hy ht) hp
  rw [Matrix.smul_mul,trace_smul,smul_eq_mul] at h₁ h₂
  rw [Matrix.add_mul,trace_add]
  linarith only [h,h₁,h₂,trace_square_sub hx hy hp]

/-- The diagonal terms are paired with the opposite exponential.
This decouples the increment from the weight in the next integration. -/
theorem resampled_trace (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hx : X.IsHermitian) (hy : Y.IsHermitian) (hs : ‖X‖ ≤ 1/32) (ht : ‖Y‖ ≤ 1/32)
    (hd : A-B = X-Y) :
    (X * cfc Real.exp A).trace + (Y * cfc Real.exp B).trace ≤
      ((X + (24:ℝ) • X^2) * cfc Real.exp B).trace +
      ((Y + (24:ℝ) • Y^2) * cfc Real.exp A).trace := by
  have he {Z : Matrix ι ι ℝ} (hz : Z.IsHermitian) : (Z + (16:ℝ) • Z^2).IsHermitian := by
    apply hz.add
    rw [IsHermitian,conjTranspose_smul,star_trivial,conjTranspose_pow,hz.eq]
  have hf (Z : Matrix ι ι ℝ) : 0 ≤ cfc Real.exp Z :=
    cfc_nonneg fun x _ => (exp_pos x).le
  have hg {Z : Matrix ι ι ℝ} (hz : Z.IsHermitian) : 0 ≤ Z^2 := by
    simpa only [sq,hz.eq] using (posSemidef_conjTranspose_mul_self Z).nonneg
  have h := trace_exp_difference (C := X + (16:ℝ) • X^2 - (Y + (16:ℝ) • Y^2))
    ha hb (by rw [← conjTranspose_eq_transpose_of_trivial]; exact (he hx).sub (he hy))
  rw [hd] at h
  replace h := h.trans (compensated_estimate hx hy hs ht (add_nonneg (hf A) (hf B)))
  have h₁ := trace_order (hg hx) (hf A)
  have h₂ := trace_order (hg hy) (hf B)
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,
    trace_sub,trace_add,trace_smul,smul_eq_mul,Matrix.zero_mul,trace_zero] at h h₁ h₂ ⊢
  linarith only [h,h₁,h₂]
end CausalEraseGatesRaiseLinearAttentionRecall
