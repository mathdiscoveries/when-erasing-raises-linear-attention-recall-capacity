/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.TraceMoment

/-!
# Two-sided deviation from normalized trace for arbitrary symmetric matrices
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
variable {q : ℕ} [NeZero q]

theorem centered_upper (B : Matrix (Fin q) (Fin q) ℝ) (hB : Bᵀ = B) (s : ℝ) :
    (spherical q).real {x | s*√((Bᵀ*B).trace) < (q:ℝ)*(x.val ⬝ᵥ (B *ᵥ x.val)) - B.trace} ≤
      2 * Real.exp (-s/4) := by
  let _ := spherical_probability q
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
  have hc : Cᵀ = C := by unfold C; rw [transpose_smul,hB]
  have ht : (Cᵀ * C).trace = 1 := by
    unfold C
    rw [transpose_smul,Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,
      smul_eq_mul,smul_eq_mul,← hs]
    field_simp
  let f (x : Direction q) := Real.exp (((q:ℝ)*(x.val ⬝ᵥ (C *ᵥ x.val)) - C.trace)/4)
  have hf : Continuous f := by simp only [f,mulVec,dotProduct]; fun_prop
  have hm := mul_meas_ge_le_integral_of_nonneg (f := f)
    (.of_forall fun _ => (Real.exp_pos _).le) (sphere_integrable hf) (Real.exp (s/4))
  apply le_of_mul_le_mul_left _ (Real.exp_pos (s/4))
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (Real.exp_pos _).le)
    (hm.trans ((centered_mgf C hc ht).trans ?_))
  · intro x hx
    apply Real.exp_le_exp.mpr
    unfold C
    rw [smul_mulVec,dotProduct_smul,trace_smul,smul_eq_mul,smul_eq_mul]
    field_simp
    exact le_of_lt hx
  rw [mul_left_comm,← Real.exp_add,show s/4 + -s/4 = 0 by ring,Real.exp_zero,mul_one]

/-- Section 1.3 with an explicit error probability and no dimension cutoff. -/
theorem centered_tail (B : Matrix (Fin q) (Fin q) ℝ) (hB : Bᵀ = B) (s : ℝ) :
    (spherical q).real {x | s*√((Bᵀ*B).trace)/q <
      |x.val ⬝ᵥ (B *ᵥ x.val) - B.trace/q|} ≤ 4 * Real.exp (-s/4) := by
  let _ := spherical_probability q
  have hn : (-B)ᵀ = -B := by rw [transpose_neg,hB]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    ((add_le_add (centered_upper B hB s) (centered_upper (-B) hn s)).trans (by linarith)))
  intro x hx
  change s*√((Bᵀ*B).trace)/q < |x.val ⬝ᵥ (B *ᵥ x.val) - B.trace/q| at hx
  have hq : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  simp only [Set.mem_union,Set.mem_ofPred_eq,transpose_neg,neg_mul_neg,neg_mulVec,
    dotProduct_neg,trace_neg]
  rcases lt_abs.mp hx with h | h
  · left
    field_simp at h
    linarith
  · right
    field_simp at h
    linarith

end CausalEraseGatesRaiseLinearAttentionRecall
