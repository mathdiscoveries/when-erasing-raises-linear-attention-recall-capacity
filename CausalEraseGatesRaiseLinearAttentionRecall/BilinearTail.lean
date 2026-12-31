/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Bilinear

/-!
# Strict bilinear tails including the zero matrix
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
variable {r d : ℕ} [NeZero r] [NeZero d]

theorem bilinear_upper (B : Matrix (Fin r) (Fin d) ℝ) (s : ℝ) :
    ((spherical d).prod (spherical r)).real
      {z | s*√((Bᵀ*B).trace) < √((r:ℝ)*d/2)*(z.2.val ⬝ᵥ (B *ᵥ z.1.val))} ≤
      √2 * Real.exp (-s) := by
  let _ := spherical_probability r
  let _ := spherical_probability d
  have hp : (Bᵀ * B).PosSemidef := by simpa using Matrix.posSemidef_conjTranspose_mul_self B
  rcases hp.trace_nonneg.eq_or_lt with h | h
  · have hz : B = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (by simpa using h.symm)
    subst B
    simp
    positivity
  let a := √((Bᵀ * B).trace)
  have ha : 0 < a := Real.sqrt_pos.mpr h
  have hs : a^2 = (Bᵀ * B).trace := Real.sq_sqrt h.le
  let C := a⁻¹ • B
  have ht : (Cᵀ * C).trace = 1 := by
    unfold C
    rw [transpose_smul,Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,
      smul_eq_mul,smul_eq_mul,← hs]
    field_simp
  let f (z : Direction d × Direction r) :=
    Real.exp (√((r:ℝ)*d/2)*(z.2.val ⬝ᵥ (C *ᵥ z.1.val)))
  have hf : Integrable f ((spherical d).prod (spherical r)) :=
    (show Continuous f by simp only [f,mulVec,dotProduct]; fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hm := mul_meas_ge_le_integral_of_nonneg (f := f)
    (.of_forall fun _ => (Real.exp_pos _).le) hf (Real.exp s)
  apply le_of_mul_le_mul_left _ (Real.exp_pos s)
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (Real.exp_pos _).le)
    (hm.trans ((bilinear_mgf C ht).trans ?_))
  · intro z hz
    apply Real.exp_le_exp.mpr
    unfold C
    rw [smul_mulVec,dotProduct_smul,smul_eq_mul]
    field_simp
    exact le_of_lt hz
  rw [mul_left_comm,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]

theorem bilinear_tail (B : Matrix (Fin r) (Fin d) ℝ) (s : ℝ) :
    ((spherical d).prod (spherical r)).real
      {z | s*√((Bᵀ*B).trace) < √((r:ℝ)*d/2)*|z.2.val ⬝ᵥ (B *ᵥ z.1.val)|} ≤
      2 * (√2 * Real.exp (-s)) := by
  let _ := spherical_probability r
  let _ := spherical_probability d
  rw [two_mul]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    (add_le_add (bilinear_upper B s) (bilinear_upper (-B) s)))
  intro z hz
  simp only [Set.mem_union,Set.mem_ofPred_eq,transpose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg,neg_mulVec,
    dotProduct_neg,mul_neg]
  apply lt_abs.mp
  rwa [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]

end CausalEraseGatesRaiseLinearAttentionRecall
