/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.EraseAction

/-!
# Bound on the old memory applied to a corrected key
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

theorem erase_column (S : Matrix (Fin r) (Fin d) ℝ) (i : Fin m)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (he : 0 ≤ E) {U V : ℝ} (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hD : (B.filter fun p => p.1 = i).card ≤ D)
    (hD' : (B.filter fun p => p.2 = i).card ≤ D)
    (hk : ∀ p ∈ B, p.1 ≠ i → |⟪K p.1,K i⟫_ℝ| ≤ A)
    (hy : ∀ p ∈ B, p.2 = i → |⟪y p.2,K i⟫_ℝ| ≤ C)
    (hy' : ∀ p ∈ B, p.2 ≠ i → |⟪y p.2,K i⟫_ℝ| ≤ E)
    (hU : ∀ p ∈ B, ‖S.toEuclideanLin (y p.2)‖ ≤ U)
    (hV : ∀ p ∈ B, ‖S.toEuclideanLin (K p.1)‖ ≤ V) :
    ‖S.toEuclideanLin ((H).toEuclideanLin (K i))‖ ≤
      (D + B.card*A)*U + (D*C + B.card*E)*V := by
  rw [erase_action,map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ B, (|⟪K p.1,K i⟫_ℝ| * U + |⟪y p.2,K i⟫_ℝ| * V) := by
      refine Finset.sum_le_sum fun p hp => ?_
      rw [map_add,map_smul,map_smul]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
      exact add_le_add (mul_le_mul_of_nonneg_left (hU p hp) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (hV p hp) (abs_nonneg _))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (sparse_key_cost B k i ha hD hk) hu)
        (mul_le_mul_of_nonneg_right (sparse_cost B _ hD' _ hc he hy hy') hv)
end CausalEraseGatesRaiseLinearAttentionRecall
