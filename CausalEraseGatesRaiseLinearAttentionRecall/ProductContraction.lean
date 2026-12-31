/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.CarriedOverlap
public import CausalEraseGatesRaiseLinearAttentionRecall.Dynamics
public import CausalEraseGatesRaiseLinearAttentionRecall.PairEstimate

/-!
# Operator contraction for arbitrary subproducts of erase factors
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {ι : Type} {d : ℕ} [NeZero d]

/-- Control both the old operator norm and the test direction used
when estimating an overlap with a key omitted from the suffix. -/
theorem product_contraction (k : ι → Direction d) (b : ι → ℝ)
    (l : List ι) (hb : ∀ t ∈ l, b t ∈ Set.Icc (0:ℝ) 1) :
    ‖(l.map fun t => 1 - b t • vecMulVec (k t).val (k t).val).prod‖ ≤ 1 := by
  let P := (l.map fun t => 1 - b t • vecMulVec (k t).val (k t).val).prod
  have h (x : Direction d) : ‖(Pᵀ).toEuclideanLin x.val‖ ≤ 1 := by
    have hs : ‖(Pᵀ).toEuclideanLin x.val‖^2 ≤ 1 := by
      rw [← real_inner_self_eq_norm_sq,← dot_real_inner]
      change (Pᵀ *ᵥ x.val) ⬝ᵥ (Pᵀ *ᵥ x.val) ≤ 1
      rw [mulVec_transpose]
      exact carried_key x k b l hb
    nlinarith
  change ‖P‖ ≤ 1
  rw [← transpose_norm,l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
  change ‖(Pᵀ).toEuclideanLin y‖ ≤ 1*‖y‖
  obtain ⟨x,hx⟩ := unit_factor y
  rw [one_mul,← hx,map_smul,norm_smul,norm_smul,mem_sphere_zero_iff_norm.mp x.property]
  exact mul_le_mul_of_nonneg_left (h x) (norm_nonneg _)

omit [NeZero d] in
theorem contraction_unit (P : Matrix (Fin d) (Fin d) ℝ) (hp : ‖P‖ ≤ 1) (z : Direction d) :
    ‖P.toEuclideanLin z.val‖ ≤ 1 := by
  have h := l2_opNorm_mulVec P z.val
  rw [mem_sphere_zero_iff_norm.mp z.property,mul_one] at h
  exact h.trans hp
end CausalEraseGatesRaiseLinearAttentionRecall
