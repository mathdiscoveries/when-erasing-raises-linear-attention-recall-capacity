/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.BlockTest

/-!
# A uniform estimate over all assignments of keys to centres
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
variable {n d m l : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "K" => EuclideanSpace ℝ (Fin d)
local notation "A" => (V →L[ℝ] K)
local notation "B" => (Fin l → V)

theorem block_union [NeZero d] {b : ℝ} (hb : 0 < b) (hl : 0 < l)
    (hd : 4*(d:ℝ) ≤ m*b^2/16) (hs : 4*(l:ℝ) ≤ m*b^2/16)
    (ht : log l ≤ n*b^2/8) :
    (Measure.pi fun _ : Fin m => spherical d).real
      {y | ∃ (f : Fin m → Fin l) (X : A), ‖X‖ ≤ 1 ∧ ∃ v : B, ‖v‖ ≤ 1 ∧
        4*(m*(b*√((n:ℝ)/d))) < ∑ i, ⟪X (v (f i)),(y i).val⟫_ℝ} ≤
      2*Real.exp (-(m:ℝ)*n*b^2/4) := by
  let _ := spherical_probability d
  have hd' := NeZero.pos d
  let a := b*√((n:ℝ)/d)
  let Z (f : Fin m → Fin l) := {y : Fin m → Direction d |
    ∃ X : A, ‖X‖ ≤ 1 ∧ ∃ v : B, ‖v‖ ≤ 1 ∧ 4*(m*a) < ∑ i, ⟪X (v (f i)),(y i).val⟫_ℝ}
  refine (measureReal_mono (s₂ := ⋃ f, Z f) (fun _ hy => Set.mem_iUnion.mpr hy)
    (measure_ne_top _ _)).trans ((measureReal_iUnion_fintype_le Z).trans
      ((Finset.sum_le_sum fun f _ => block_test (by unfold a; positivity : 0 ≤ a) f).trans ?_))
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_fin,Nat.cast_pow]
  have h : -(m:ℝ)*d*a^2/2 = -(m:ℝ)*n*b^2/2 := by
    unfold a
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    field_simp
  rw [h,show (l:ℝ)^m = Real.exp (m*log l) by rw [Real.exp_nat_mul,Real.exp_log (by positivity)],
    show (5:ℝ)^(n*d) = Real.exp (↑(n*d)*log 5) by rw [Real.exp_nat_mul,Real.exp_log (by norm_num)],
    show (5:ℝ)^(l*n) = Real.exp (↑(l*n)*log 5) by rw [Real.exp_nat_mul,Real.exp_log (by norm_num)],
    mul_left_comm _ (2:ℝ),mul_left_comm _ (2:ℝ),mul_left_comm _ (2:ℝ),
    ← Real.exp_add,← Real.exp_add,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  push_cast
  have h5 : log 5 ≤ 4 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5)]
  linarith [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_left h5 (show (0:ℝ) ≤ n*d by positivity),
    mul_le_mul_of_nonneg_left h5 (show (0:ℝ) ≤ l*n by positivity)]

end CausalEraseGatesRaiseLinearAttentionRecall
