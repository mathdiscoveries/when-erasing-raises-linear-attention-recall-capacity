/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Packing

/-!
# Extension of covariance estimates from a finite net to the full sphere
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open scoped InnerProductSpace RealInnerProductSpace
variable {q m : ℕ} {θ : ℝ}

/-- Energy of a test vector in a retained subfamily, scaled by the ambient dimension. -/
@[expose] noncomputable def projectionEnergy (y : Fin m → Direction q) (s : Finset (Fin m))
    (x : EuclideanSpace ℝ (Fin q)) : ℝ :=
  ∑ i ∈ s, (q:ℝ)*⟪x,(y i).val⟫_ℝ^2

theorem energy_le_full (y : Fin m → Direction q) (s : Finset (Fin m))
    (x : EuclideanSpace ℝ (Fin q)) :
    projectionEnergy y s x ≤ projectionEnergy y Finset.univ x :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)

theorem energy_transfer (y : Fin m → Direction q) (s : Finset (Fin m))
    (u x : EuclideanSpace ℝ (Fin q)) (hθ : 0 < θ) :
    projectionEnergy y s u ≤ (1+θ)*projectionEnergy y s x +
      (1+1/θ)*projectionEnergy y Finset.univ (u-x) := by
  refine le_trans (b := (1+θ)*projectionEnergy y s x + (1+1/θ)*projectionEnergy y s (u-x))
    ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (energy_le_full _ _ _) (by positivity)))
  unfold projectionEnergy
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [inner_sub_left,mul_left_comm (1+θ),mul_left_comm (1+1/θ),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  field_simp
  nlinarith [sq_nonneg ((1+θ)*⟪x,(y i).val⟫_ℝ-⟪u,(y i).val⟫_ℝ)]

/-- The maximizing pole allows the transfer error to be absorbed. -/
theorem energy_max (y : Fin m → Direction q) (x : Direction q) :
    ∃ v : Direction q, ∀ z : EuclideanSpace ℝ (Fin q),
      projectionEnergy y Finset.univ z ≤ ‖z‖^2*projectionEnergy y Finset.univ v.val := by
  have hc : Continuous (fun u : Direction q => projectionEnergy y Finset.univ u.val) := by
    unfold projectionEnergy
    fun_prop
  let _ : Nonempty (Direction q) := ⟨x⟩
  obtain ⟨v,_,hv⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := Direction q)) hc.continuousOn
  refine ⟨v,fun z => ?_⟩
  by_cases hz : z = 0
  · simp [hz,projectionEnergy]
  have hp := norm_pos_iff.mpr hz
  let a : Direction q := ⟨‖z‖⁻¹ • z,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne'])⟩
  calc
    _ = ‖z‖^2*projectionEnergy y Finset.univ a.val := by
      unfold projectionEnergy
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [a,real_inner_smul_left]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (hv (Set.mem_univ a)) (sq_nonneg _)

end CausalEraseGatesRaiseLinearAttentionRecall
