/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.MixedTrace

/-!
# Trace inequality for a pair of symmetric matrices
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix Unitary
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A B C U V : Matrix ι ι ℝ}

theorem mixed_both (hu : U * Uᵀ = 1) (hv : V * Vᵀ = 1)
    (hc : Cᵀ = C) {f g : ι → ℝ}
    (ha : A = U * diagonal f * Uᵀ) (hb : B = V * diagonal g * Vᵀ) :
    (C^2 * (A+B)).trace = ∑ i, ∑ j, (Uᵀ * C * V) i j ^ 2 * (f i + g j) := by
  have he (i j : ι) : (Vᵀ * C * U) j i = (Uᵀ * C * V) i j := by
    change ((Vᵀ * C * U)ᵀ) i j = _
    rw [transpose_mul,transpose_mul,transpose_transpose,hc,Matrix.mul_assoc]
  rw [Matrix.mul_add,trace_add,mixed_weight hv hc ha,mixed_weight hu hc hb,
    Finset.sum_comm (f := fun i j => (Vᵀ * C * U) i j ^ 2 * f j)]
  simp only [he,mul_add,Finset.sum_add_distrib]

theorem exp_basis (ha : A.IsHermitian) :
    ∃ (U : Matrix ι ι ℝ) (x : ι → ℝ), U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧
      A = U * diagonal x * Uᵀ ∧ cfc Real.exp A = U * diagonal (Real.exp ∘ x) * Uᵀ := by
  refine ⟨ha.eigenvectorUnitary,ha.eigenvalues,?_,?_,?_,?_⟩
  · rw [← conjTranspose_eq_transpose_of_trivial]
    exact coe_mul_star_self _
  · rw [← conjTranspose_eq_transpose_of_trivial]
    exact coe_star_mul_self ha.eigenvectorUnitary
  · rw [← conjTranspose_eq_transpose_of_trivial]
    exact ha.spectral_theorem
  · rw [← conjTranspose_eq_transpose_of_trivial,ha.cfc_eq,IsHermitian.cfc,
      conjStarAlgAut_apply]
    rfl

/-- This permits resampling a summand even when it does not commute with the sum. -/
theorem trace_exp_difference (ha : A.IsHermitian) (hb : B.IsHermitian) (hc : Cᵀ = C) :
    (C * (cfc Real.exp A - cfc Real.exp B)).trace ≤
      ((C^2+(A-B)^2) * (cfc Real.exp A + cfc Real.exp B)).trace := by
  obtain ⟨U,x,hu,hu',hax,hea⟩ := exp_basis ha
  obtain ⟨V,y,hv,hv',hby,heb⟩ := exp_basis hb
  have hd : (A-B)ᵀ = A-B := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact ha.sub hb
  rw [mixed_pairing hu hv hc,Matrix.add_mul,trace_add,mixed_both hu hv hc hea heb,
    mixed_both hu hv hd hea heb,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mixed_difference hu' hv' hea heb,mixed_difference hu' hv' hax hby,← add_mul]
  exact scalar_exp_difference _ _ _ _
end CausalEraseGatesRaiseLinearAttentionRecall
