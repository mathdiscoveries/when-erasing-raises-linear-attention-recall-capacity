/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.SparseCost

/-!
# Action of the two summands of the symmetric repair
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

theorem erase_action (z : EuclideanSpace ℝ (Fin d)) :
    (H).toEuclideanLin z = ∑ p ∈ B, (⟪K p.1,z⟫_ℝ • y p.2 + ⟪y p.2,z⟫_ℝ • K p.1) := by
  rw [transpose_sum,← Finset.sum_add_distrib,map_sum,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_add,LinearMap.add_apply,transpose_vecMulVec]
  ext j
  simp [vecMulVec_mulVec,dot_real_inner,mul_comm]

theorem erase_response (i : Fin m) (u : EuclideanSpace ℝ (Fin d)) :
    ⟪u,(H).toEuclideanLin (K i)⟫_ℝ =
      ∑ p ∈ B, (⟪u,y p.2⟫_ℝ * ⟪K p.1,K i⟫_ℝ + ⟪u,K p.1⟫_ℝ * ⟪y p.2,K i⟫_ℝ) := by
  rw [erase_action,inner_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,mul_comm,mul_comm ⟪y p.2,K i⟫_ℝ]

end CausalEraseGatesRaiseLinearAttentionRecall
