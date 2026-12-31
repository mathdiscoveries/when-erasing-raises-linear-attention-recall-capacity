/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.TraceIntegral

/-!
# Trace bounds for the exponential of the operator norm
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {A B X Y P : Matrix ι ι ℝ}

omit [Nonempty ι] in
theorem trace_tangent (ha : A.IsHermitian) :
    (cfc Real.exp A).trace ≤ (Fintype.card ι:ℝ) + (A * cfc Real.exp A).trace := by
  have h : cfc Real.exp A ≤ cfc (fun x : ℝ => 1+x*exp x) A := by
    refine cfc_mono ?_
    intro x _
    have e := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
    rw [← exp_add,neg_add_cancel,exp_zero] at e
    linarith
  have hs := ha.isSelfAdjoint
  rw [cfc_const_add ..,map_one,cfc_mul ..,cfc_id' ℝ A hs] at h
  simpa only [trace_add,trace_one,Matrix.mul_one] using
    trace_order h (show (0 : Matrix ι ι ℝ) ≤ 1 from zero_le_one)

omit [Nonempty ι] in
theorem trace_eigen (ha : A.IsHermitian) {x : ℝ} (hx : x ∈ spectrum ℝ A) :
    exp x ≤ (cfc Real.exp A).trace := by
  rw [ha.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i,rfl⟩ := hx
  rw [ha.cfc_eq,IsHermitian.cfc,Unitary.conjStarAlgAut_apply,trace_mul_cycle,
    Unitary.coe_star_mul_self,one_mul,trace_diagonal]
  exact Finset.single_le_sum (f := fun j => exp (ha.eigenvalues j))
    (fun _ _ => (exp_pos _).le) (Finset.mem_univ i)

/-- Use both signs of the sum for the operator norm. -/
theorem trace_norm_exp (ha : A.IsHermitian) :
    exp ‖A‖ ≤ (cfc Real.exp A).trace + (cfc Real.exp (-A)).trace := by
  have h (Z : Matrix ι ι ℝ) : 0 ≤ (cfc Real.exp Z).trace :=
    (show 0 ≤ cfc Real.exp Z from cfc_nonneg fun x _ => (exp_pos x).le).posSemidef.trace_nonneg
  obtain ⟨x,hx,he⟩ := (IsometricContinuousFunctionalCalculus.isGreatest_norm_spectrum
    (𝕜 := ℝ) A ha.isSelfAdjoint).1
  change ‖x‖ = ‖A‖ at he
  rw [← he,Real.norm_eq_abs]
  rcases le_total 0 x with hp|hp
  · rw [abs_of_nonneg hp]
    exact (trace_eigen ha hx).trans (le_add_of_nonneg_right (h _))
  rw [abs_of_nonpos hp]
  refine (trace_eigen ha.neg ?_).trans (le_add_of_nonneg_left (h _))
  rw [← spectrum.neg_eq,Set.mem_neg,neg_neg]
  exact hx
end CausalEraseGatesRaiseLinearAttentionRecall
