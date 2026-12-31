/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.EraseFirst

/-!
# Both contributions to the erase score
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

theorem erase_score (i l : Fin m) (u : EuclideanSpace ℝ (Fin d))
    (ha : 0 ≤ A) (hc : 0 ≤ C) (he : 0 ≤ E) {R F : ℝ} (hr : 0 ≤ R) (hf : 0 ≤ F)
    (hD : (B.filter fun p => p.1 = i).card ≤ D)
    (hD' : ∀ j, (B.filter fun p => p.2 = j).card ≤ D)
    (hk : ∀ p ∈ B, p.1 ≠ i → |⟪K p.1,K i⟫_ℝ| ≤ A)
    (hy : ∀ p ∈ B, p.2 = l → ⟪u,y p.2⟫_ℝ = 2)
    (hy' : ∀ p ∈ B, p.2 ≠ l → |⟪u,y p.2⟫_ℝ| ≤ C)
    (hu : ∀ p ∈ B, |⟪u,K p.1⟫_ℝ| ≤ R)
    (hz : ∀ p ∈ B, p.2 = i → |⟪y p.2,K i⟫_ℝ| ≤ F)
    (hz' : ∀ p ∈ B, p.2 ≠ i → |⟪y p.2,K i⟫_ℝ| ≤ E) :
    |⟪u,(H).toEuclideanLin (K i)⟫_ℝ - (if (i,l) ∈ B then 2 else 0)| ≤
      D*(2*A) + C*(D + B.card*A) + R*(D*F + B.card*E) := by
  rw [erase_response,Finset.sum_add_distrib,add_sub_right_comm]
  refine (abs_add_le _ _).trans (add_le_add
    (erase_first B k y i l u ha hc hD (hD' l) hk hy hy') ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sparse_cost B _ (hD' i) _ hf he hz hz') hr)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hu p hp) (abs_nonneg _)
end CausalEraseGatesRaiseLinearAttentionRecall
