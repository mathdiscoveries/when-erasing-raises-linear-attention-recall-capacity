/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.CrossMoments

/-!
# Stopping level and cross term tails
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
variable {r d m : ℕ} [NeZero r] [NeZero d]

/-- Conditional estimates for the cross term when the past is below the stopping level. -/
theorem cross_bounds (B : Matrix (Fin r) (Fin d) ℝ)
    (hb : (Bᵀ*B).trace ≤ 2 * ((r:ℝ)*d)) {a : ℝ} (ha : 0 < a) :
    let μ := (spherical d).prod (spherical r)
    let Y (z : Direction d × Direction r) := 2 * (z.2.val ⬝ᵥ (B *ᵥ z.1.val))
    Measurable Y ∧ Integrable Y μ ∧ Integrable (fun z => ‖Y z‖^2) μ ∧
      (∫ z, ‖Y z‖^2 ∂μ) ≤ 8 ∧ μ.real {z | a/4 < ‖Y z‖} ≤
      2 * (√2 * exp (-(a/16))) ∧ (∫ z, Y z ∂μ) = 0 := by
  intro μ Y
  let _ := spherical_probability r
  let _ := spherical_probability d
  have hr : 0 < (r:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  have hd : 0 < (d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have h : Continuous Y := by simp only [Y,dotProduct,mulVec]; fun_prop
  refine ⟨h.measurable,h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    (h.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    ?_,?_,(cross_moments B).1⟩
  · rw [(cross_moments B).2]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  refine (measureReal_mono ?_).trans (bilinear_tail B (a/16))
  intro z hz
  simp only [Set.mem_ofPred_eq,Y,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hz
  have hs : √((Bᵀ*B).trace) ≤ 2 * √((r:ℝ)*d/2) := by
    conv_rhs => lhs; rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    linarith
  change a/16 * √((Bᵀ*B).trace) < _
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hs (by positivity)) ?_
  rw [show a/16 * (2 * √((r:ℝ)*d/2)) = √((r:ℝ)*d/2) * (a/8) by ring]
  exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
end CausalEraseGatesRaiseLinearAttentionRecall
