/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.NormBounds

/-!
# Deterministic control of the discrepancy between the clipped mean and the ideal factor
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix
open scoped Matrix.Norms.Frobenius
variable {ι : Type*} {r d : ℕ} [NeZero d]

/-- In (3.12) take B to be the mean of the clipped rank-one erasure. The
sum inside the norm then uses the corresponding centered rank-one terms. -/
theorem product_bias (M : Matrix (Fin r) (Fin d) ℝ)
    (k : ι → Direction d) (b : ι → ℝ) (l : List ι)
    (hb : ∀ t ∈ l, b t ∈ Set.Icc (0:ℝ) 1)
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) (hf : √((Hᵀ*H).trace) ≤ 1/2)
    {β : ℝ} (hβ : β ∈ Set.Icc (0:ℝ) 1) {T : ℕ} (hT : 0 < T) (hl : l.length ≤ T)
    (B : Matrix (Fin d) (Fin d) ℝ) {a : ℝ} (ha : 0 ≤ a) :
    let A := (1-β/d) • cfc (fun x : ℝ => (1-x)^((1:ℝ)/T)) H
    let Y := fun t => b t • vecMulVec (k t).val (k t).val
    let X := fun t => 1 - Y t
    (∀ i j, |(1-A-B) i j| ≤ a) →
    ‖M * (l.map X).prod - M * A^l.length +
      ∑ i : Fin l.length, M * ((l.take i.val).map X).prod * (Y l[i.val]-B) *
        A^(l.length-(i.val+1))‖ ≤ 2*T*‖M‖*(d*a) := by
  intro A Y X he
  have hD := entry_envelope ha he
  rw [product_error,← Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin l.length, 2*‖M‖*(d*a) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hq : l.length-(i.val+1) ≤ T := le_trans (Nat.sub_le _ _) hl
      have hh := prefix_norm M k b (l.take i.val)
        (fun t ht => hb t (List.mem_of_mem_take ht))
      have hi : X l[i.val] - A + (Y l[i.val] - B) = 1-A-B := by
        unfold X
        abel
      rw [← Matrix.add_mul,← Matrix.mul_add,hi]
      refine (suffix_norm _ hH hf hβ hT hq).trans ?_
      rw [mul_assoc 2]
      exact mul_le_mul_of_nonneg_left ((frobenius_norm_mul _ _).trans
        (mul_le_mul hh hD (norm_nonneg _) (norm_nonneg _))) (by norm_num)
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      calc
        _ ≤ (T:ℝ)*(2*‖M‖*(d*a)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (by positivity)
        _ = _ := by ring

end CausalEraseGatesRaiseLinearAttentionRecall
