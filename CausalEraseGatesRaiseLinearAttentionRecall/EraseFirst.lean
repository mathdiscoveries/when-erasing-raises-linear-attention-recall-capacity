/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.EraseAction

/-!
# The leading correction on a flagged pair
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix
open scoped InnerProductSpace RealInnerProductSpace
variable {m r d D : ℕ} (B : Finset (Fin m × Fin m)) (k : Fin m → Direction d)
  (y : Fin m → EuclideanSpace ℝ (Fin d))
  {A C E : ℝ}
local notation "K" => (fun (i : Fin m) => Subtype.val (k i))
local notation "G" => (∑ p ∈ B, vecMulVec (WithLp.ofLp (y (Prod.snd p))) (WithLp.ofLp (K (Prod.fst p))))
local notation "H" => (G + Gᵀ)

theorem erase_first (i l : Fin m) (u : EuclideanSpace ℝ (Fin d))
    (ha : 0 ≤ A) (hc : 0 ≤ C)
    (hD : (B.filter fun p => p.1 = i).card ≤ D)
    (hD' : (B.filter fun p => p.2 = l).card ≤ D)
    (hk : ∀ p ∈ B, p.1 ≠ i → |⟪K p.1,K i⟫_ℝ| ≤ A)
    (hy : ∀ p ∈ B, p.2 = l → ⟪u,y p.2⟫_ℝ = 2)
    (hy' : ∀ p ∈ B, p.2 ≠ l → |⟪u,y p.2⟫_ℝ| ≤ C) :
    |(∑ p ∈ B, ⟪u,y p.2⟫_ℝ * ⟪K p.1,K i⟫_ℝ) -
      (if (i,l) ∈ B then 2 else 0)| ≤ D*(2*A) + C*(D + B.card*A) := by
  let F := fun p : Fin m × Fin m =>
    ⟪u,y p.2⟫_ℝ * ⟪K p.1,K i⟫_ℝ - (if p = (i,l) then 2 else 0)
  have hF : ∑ p ∈ B, F p = (∑ p ∈ B, ⟪u,y p.2⟫_ℝ * ⟪K p.1,K i⟫_ℝ) -
      (if (i,l) ∈ B then 2 else 0) := by simp [F,Finset.sum_sub_distrib]
  rw [← hF]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ B, ((if p.2 = l then 2*A else 0) + C * |⟪K p.1,K i⟫_ℝ|) := by
      refine Finset.sum_le_sum fun p hp => ?_
      dsimp only [F]
      split
      next h =>
        subst p
        rw [ite_eq_left rfl,hy _ hp rfl,real_inner_self_eq_norm_sq,
          mem_sphere_zero_iff_norm.mp (k i).property]
        norm_num
        positivity
      next h =>
        rw [sub_zero,abs_mul]
        split
        next hl =>
          have hi : p.1 ≠ i := fun ht => h (Prod.ext ht hl)
          rw [hy p hp hl,abs_of_pos (by norm_num : (0:ℝ) < 2)]
          exact (mul_le_mul_of_nonneg_left (hk p hp hi) (by norm_num : (0:ℝ) ≤ 2)).trans
            (le_add_of_nonneg_right (by positivity))
        next hl =>
          rw [zero_add]
          exact mul_le_mul_of_nonneg_right (hy' p hp hl) (abs_nonneg _)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,
        ← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hD') (by positivity))
        (mul_le_mul_of_nonneg_left (sparse_key_cost B k i ha hD hk) hc)

end CausalEraseGatesRaiseLinearAttentionRecall
