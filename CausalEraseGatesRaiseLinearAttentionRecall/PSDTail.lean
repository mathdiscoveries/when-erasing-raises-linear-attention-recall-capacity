/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.PSD
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real

/-!
# Trace-normalized exponential bound and upper tail for positive quadratic forms
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
variable {q : ℕ} [NeZero q]

theorem psd_mgf {B : Matrix (Fin q) (Fin q) ℝ} (hB : B.PosSemidef) (ht : B.trace = 1)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1/2) :
    (∫ x : Direction q, Real.exp (θ*q*dotProduct x.val (B.mulVec x.val)) ∂spherical q) ≤
      1 / √(1-2*θ) := by
  obtain ⟨_,w,u,hw,hs,h⟩ := psd_expansion hB
  simp_rw [h]
  exact mixture_mgf u hw (hs.trans ht) hθ hθ'

/-- Section 1.2 uses a strict upper tail so the zero form needs no threshold convention. -/
theorem psd_tail {B : Matrix (Fin q) (Fin q) ℝ} (hB : B.PosSemidef) (s : ℝ) :
    (spherical q).real {x | s*B.trace < (q:ℝ)*dotProduct x.val (B.mulVec x.val)} ≤
      √2 * Real.exp (-s/4) := by
  let _ := spherical_probability q
  rcases hB.trace_nonneg.eq_or_lt with he | he
  · have hb := hB.trace_eq_zero_iff.mp he.symm
    subst B
    simp
    positivity
  let C := B.trace⁻¹ • B
  have hc : C.PosSemidef := hB.smul (inv_nonneg.mpr he.le)
  have ht : C.trace = 1 := by
    unfold C
    rw [trace_smul,smul_eq_mul,inv_mul_cancel₀ he.ne']
  let f (x : Direction q) := Real.exp ((1/4:ℝ)*q*dotProduct x.val (C.mulVec x.val))
  have hf : Continuous f := by
    unfold f
    simp only [mulVec,dotProduct]
    fun_prop
  have hm := mul_meas_ge_le_integral_of_nonneg (f := f)
    (.of_forall fun _ => (Real.exp_pos _).le) (sphere_integrable hf) (Real.exp (s/4))
  apply le_of_mul_le_mul_left _ (Real.exp_pos (s/4))
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (Real.exp_pos _).le)
    (hm.trans ((psd_mgf hc ht (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).trans ?_))
  · intro x hx
    apply Real.exp_le_exp.mpr
    unfold C
    rw [smul_mulVec,dotProduct_smul,smul_eq_mul]
    field_simp
    exact le_of_lt hx
  rw [mul_left_comm,← Real.exp_add,show s/4 + -s/4 = 0 by ring,Real.exp_zero,mul_one,
    show (1:ℝ)-2*(1/4) = 2⁻¹ by norm_num,Real.sqrt_inv,one_div,inv_inv]

end CausalEraseGatesRaiseLinearAttentionRecall
