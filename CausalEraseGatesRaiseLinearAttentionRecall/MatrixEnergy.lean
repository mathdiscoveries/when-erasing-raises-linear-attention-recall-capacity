/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Duality

/-!
# Lifting the covariance interval to matrix readout energies
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
variable {r d m : ℕ} {L U : ℝ}
local notation "K" => EuclideanSpace ℝ (Fin d)

theorem energy_interval {y : Fin m → Direction d} {s : Finset (Fin m)}
    (h : ∀ x : Direction d, projectionEnergy y s x.val ∈ Set.Icc L U) (z : K) :
    projectionEnergy y s z ∈ Set.Icc (L*‖z‖^2) (U*‖z‖^2) := by
  by_cases hz : z = 0
  · simp [hz,projectionEnergy]
  have hp := norm_pos_iff.mpr hz
  let a : Direction d := ⟨‖z‖⁻¹ • z,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne'])⟩
  have he : projectionEnergy y s z = projectionEnergy y s a.val * ‖z‖^2 := by
    unfold projectionEnergy
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [a,real_inner_smul_left]
    field_simp
  rw [he]
  exact ⟨mul_le_mul_of_nonneg_right (h a).1 (sq_nonneg _),
    mul_le_mul_of_nonneg_right (h a).2 (sq_nonneg _)⟩

theorem matrix_energy {y : Fin m → Direction d} {s : Finset (Fin m)}
    (h : ∀ x : Direction d, projectionEnergy y s x.val ∈ Set.Icc L U)
    (S : Matrix (Fin r) (Fin d) ℝ) :
    (∑ i ∈ s, (d:ℝ)*∑ b, (S *ᵥ (y i).val) b ^ 2) ∈ Set.Icc (L*‖S‖^2) (U*‖S‖^2) := by
  let z (b : Fin r) : K := WithLp.toLp 2 (S b)
  have he : ‖S‖^2 = ∑ b, ‖z b‖^2 := by
    rw [frobenius_norm_def,← Real.sqrt_eq_rpow,Real.sq_sqrt (by positivity)]
    simp [PiLp.norm_sq_eq_of_L2,z]
  have hs : (∑ i ∈ s, (d:ℝ)*∑ b, (S *ᵥ (y i).val) b ^ 2) =
      ∑ b, projectionEnergy y s (z b) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [projectionEnergy,z,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,mulVec,mul_comm]
  rw [he,hs,Finset.mul_sum,Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun b _ => (energy_interval h (z b)).1,
    Finset.sum_le_sum fun b _ => (energy_interval h (z b)).2⟩

end CausalEraseGatesRaiseLinearAttentionRecall
