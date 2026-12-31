/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.RankEstimate

/-!
# Matrix means of unit and corrective writes
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
variable {r d : ℕ} [NeZero r] [NeZero d]

omit [NeZero d] [NeZero r] in
theorem coordinate_mean (i : Fin r) : (∫ x : Direction r, x.val i ∂spherical r) = 0 := by
  have h := integral_rotate (q := r) (LinearIsometryEquiv.neg ℝ)
    (fun x => x i) (by fun_prop)
  have hn (x : EuclideanSpace ℝ (Fin r)) : LinearIsometryEquiv.neg ℝ x i = -x i := rfl
  simp_rw [hn,integral_neg] at h
  linarith

theorem rank_mean (r d : ℕ) [NeZero r] [NeZero d] :
    (∫ z : Direction d × Direction r, vecMulVec z.2.val z.1.val
      ∂(spherical d).prod (spherical r)) = 0 := by
  let _ := spherical_probability r
  let _ := spherical_probability d
  have hi := (rank_continuous (d := d) (r := r)).integrable_of_hasCompactSupport
    (μ := (spherical d).prod (spherical r)) (HasCompactSupport.of_compactSpace _)
  ext i j
  rw [matrix_entry hi]
  have he (x : Direction d × Direction r) :
      x.2.val i * x.1.val j = x.1.val j * x.2.val i := mul_comm _ _
  simp only [vecMulVec_apply,he,Matrix.zero_apply]
  rw [integral_prod_mul (fun x : Direction d => x.val j) (fun y : Direction r => y.val i)]
  simp [coordinate_mean]

/-- Drift of the write epoch before imposing any cutoff on its scalar coefficient. -/
theorem correction_mean (G : Matrix (Fin r) (Fin d) ℝ) (c T : ℝ) :
    (∫ z : Direction d × Direction r,
      (c - ((r:ℝ)*(d:ℝ))/T * (z.2.val ⬝ᵥ (G *ᵥ z.1.val))) • vecMulVec z.2.val z.1.val
      ∂(spherical d).prod (spherical r)) = -(T⁻¹ • G) := by
  let _ := spherical_probability r
  let _ := spherical_probability d
  let μ := (spherical d).prod (spherical r)
  let w (z : Direction d × Direction r) := z.2.val ⬝ᵥ (G *ᵥ z.1.val)
  let Y (z : Direction d × Direction r) := vecMulVec z.2.val z.1.val
  have hc : Continuous w := by simp only [w,dotProduct,mulVec]; fun_prop
  have hy : Continuous Y := rank_continuous
  have hi : Integrable Y μ := hy.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun z => w z • Y z) μ :=
    (hc.smul hy).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : (∫ z, w z • Y z ∂μ) = ((r:ℝ)*(d:ℝ))⁻¹ • G := by
    ext i j
    rw [matrix_entry hj]
    simp only [Matrix.smul_apply,smul_eq_mul,Y,vecMulVec_apply,w,← mul_assoc,μ]
    rw [write_mean,div_eq_mul_inv,mul_comm]
  simp only [sub_smul,← smul_smul]
  have h1 : Integrable (fun z => c • Y z) μ := hi.smul c
  have h2 : Integrable (fun z => (((r:ℝ)*(d:ℝ))/T) • (w z • Y z)) μ := hj.smul (((r:ℝ)*(d:ℝ))/T)
  rw [integral_sub h1 h2,integral_smul,integral_smul,he,smul_smul]
  have h0 : (∫ z, Y z ∂μ) = 0 := rank_mean r d
  rw [h0,smul_zero,zero_sub,show (r:ℝ)*(d:ℝ)/T * ((r:ℝ)*(d:ℝ))⁻¹ = T⁻¹ by
    rw [div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne r))
      (Nat.cast_ne_zero.mpr (NeZero.ne d))),one_mul]]
end CausalEraseGatesRaiseLinearAttentionRecall
