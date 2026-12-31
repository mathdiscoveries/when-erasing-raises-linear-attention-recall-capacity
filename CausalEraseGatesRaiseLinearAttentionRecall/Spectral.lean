/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Real.Sqrt

/-!
# Frobenius norm of a function of a symmetric matrix
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix Unitary
variable {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}

theorem spectral_squares (hH : H.IsHermitian) (f : ℝ → ℝ) :
    ((cfc f H)ᵀ * cfc f H).trace = ∑ i, f (hH.eigenvalues i) ^ 2 := by
  have he : (cfc f H)ᵀ = cfc f H := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (cfc_predicate f H : IsSelfAdjoint (cfc f H))
  rw [he,hH.cfc_eq,IsHermitian.cfc,← map_mul,conjStarAlgAut_apply,trace_mul_cycle,
    coe_star_mul_self,one_mul,diagonal_mul_diagonal,trace_diagonal]
  simp [sq]

theorem spectrum_half (hH : H.IsHermitian) (hf : √((Hᵀ*H).trace) ≤ 1/2) :
    spectrum ℝ H ⊆ Set.Icc (-(1/2):ℝ) (1/2) := by
  rw [hH.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i,rfl⟩
  have he := spectral_squares hH id
  rw [cfc_id ℝ H hH.isSelfAdjoint] at he
  rw [he] at hf
  apply abs_le.mp
  rw [← Real.sqrt_sq_eq_abs]
  exact (Real.sqrt_le_sqrt (Finset.single_le_sum
    (f := fun j => (hH.eigenvalues j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))).trans hf

end CausalEraseGatesRaiseLinearAttentionRecall
