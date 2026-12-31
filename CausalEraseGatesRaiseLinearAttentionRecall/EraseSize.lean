/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.SparseCost
public import CausalEraseGatesRaiseLinearAttentionRecall.NormBounds

/-!
# Symmetry and the Frobenius cutoff for the erase repair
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

open scoped Matrix.Norms.Frobenius

theorem erase_symmetric : (H).IsHermitian := by
  rw [IsHermitian,conjTranspose_eq_transpose_of_trivial,transpose_add,transpose_transpose,add_comm]

/-- The Gram expansion before symmetrizing in (3.11). -/
theorem erase_gram :
    (Gᵀ * G).trace = ∑ p ∈ B, ∑ q ∈ B, ⟪y q.2,y p.2⟫_ℝ * ⟪K q.1,K p.1⟫_ℝ := by
  rw [Finset.mul_sum,trace_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [transpose_sum,Finset.sum_mul,trace_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [transpose_vecMulVec,vecMulVec_mul_vecMulVec,trace_vecMulVec,dotProduct_smul,
    smul_eq_mul,dot_real_inner,dot_real_inner]

theorem erase_size (ha : 0 ≤ A) (hc : 0 ≤ C) (he : 0 ≤ E)
    (hD : ∀ i, (B.filter fun p => p.1 = i).card ≤ D)
    (hD' : ∀ j, (B.filter fun p => p.2 = j).card ≤ D)
    (hk : ∀ p ∈ B, ∀ q ∈ B, q.1 ≠ p.1 → |⟪K q.1,K p.1⟫_ℝ| ≤ A)
    (hy : ∀ p ∈ B, |⟪y p.2,y p.2⟫_ℝ| ≤ C)
    (hyy : ∀ p ∈ B, ∀ q ∈ B, q.2 ≠ p.2 → |⟪y q.2,y p.2⟫_ℝ| ≤ E) :
    √((Hᵀ*H).trace) ≤ 2*√(B.card*(D*C + E*(D + B.card*A))) := by
  rw [← frobenius_trace]
  refine (norm_add_le _ _).trans ?_
  rw [frobenius_norm_transpose,← two_mul,frobenius_trace,erase_gram]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun p hp => ?_
  refine (Finset.sum_le_sum fun q (_ : q ∈ B) => le_abs_self _).trans ?_
  refine sparse_mixed_cost B _ (hD' p.2) (fun q => ⟪y q.2,y p.2⟫_ℝ)
    (fun q => ⟪K q.1,K p.1⟫_ℝ) hc he
    (sparse_key_cost B k p.1 ha (hD p.1) (hk p hp)) ?_ (hyy p hp)
  intro q _ hq
  rw [hq,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (unit_overlap _ _)).trans (hy p hp)
end CausalEraseGatesRaiseLinearAttentionRecall
