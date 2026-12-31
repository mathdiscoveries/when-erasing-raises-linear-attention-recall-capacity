/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Scalar estimate for fractional powers near one
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


/-- The one-variable estimate behind the erase correction and its partial products. -/
theorem root_scalar {p x : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hx : |x| ≤ 1/2) :
    |1 - (1-x)^p| ≤ 2*p*|x| := by
  have h := hp.1
  have hx' := le_abs_self x
  have ha : 0 < 1-x := by linarith
  have hl : -2*|x| ≤ log (1-x) := by
    have ht := log_le_sub_one_of_pos (inv_pos.mpr ha)
    rw [log_inv] at ht
    have hc : (1-x)⁻¹ ≤ 1 + 2*|x| := by
      rw [inv_eq_one_div, div_le_iff₀ ha]
      nlinarith [mul_le_mul_of_nonneg_left (hx'.trans hx) (abs_nonneg x)]
    linarith
  apply abs_le.mpr
  constructor
  · have hu := rpow_one_add_le_one_add_mul_self (show -1 ≤ -x by linarith) h hp.2
    rw [← sub_eq_add_neg] at hu
    linarith [mul_le_mul_of_nonneg_left (neg_le_abs x) h, mul_nonneg h (abs_nonneg x)]
  · rw [rpow_def_of_pos ha]
    linarith [add_one_le_exp (log (1-x)*p),mul_le_mul_of_nonneg_right hl h]

end CausalEraseGatesRaiseLinearAttentionRecall
