/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.SparseCost

/-!
# Scaled adjoint vectors in the symmetric correction
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix
open scoped InnerProductSpace RealInnerProductSpace
variable {d : ℕ} {a C : ℝ} {v : EuclideanSpace ℝ (Fin d)}
local notation "Y" => ((2/‖v‖^2 : ℝ) • v)

theorem scaled_pairing (ha : 0 < a) (hv : a ≤ ‖v‖^2) :
    ⟪v,Y⟫_ℝ = 2 ∧ ‖Y‖ ≤ 2/√a := by
  have hp : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (by
    intro he
    rw [← he] at hv
    linarith)
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,norm_smul,Real.norm_of_nonneg
    (by positivity : (0:ℝ) ≤ 2/‖v‖^2)]
  constructor
  · exact div_mul_cancel₀ _ (by positivity)
  calc
    _ = 2/‖v‖ := by field_simp
    _ ≤ _ := by
      have he : √a ≤ ‖v‖ := (Real.sqrt_le_sqrt hv).trans_eq (Real.sqrt_sq hp.le)
      gcongr

theorem scaled_overlap (ha : 0 < a) (hv : a ≤ ‖v‖^2)
    {z : EuclideanSpace ℝ (Fin d)} (hz : |⟪v,z⟫_ℝ| ≤ C) :
    |⟪Y,z⟫_ℝ| ≤ 2/a*C := by
  rw [real_inner_smul_left,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2/‖v‖^2)]
  exact mul_le_mul (by gcongr) hz (abs_nonneg _) (by positivity)

theorem scaled_gram (ha : 0 < a) (hv : a ≤ ‖v‖^2)
    {z : EuclideanSpace ℝ (Fin d)} (hz : a ≤ ‖z‖^2)
    (h : |⟪v,z⟫_ℝ| ≤ C) :
    |⟪Y,(2/‖z‖^2 : ℝ) • z⟫_ℝ| ≤ 2/a*(2/a*C) := by
  rw [real_inner_smul_right,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2/‖z‖^2)]
  exact mul_le_mul (by gcongr) (scaled_overlap ha hv h) (abs_nonneg _) (by positivity)

theorem scaled_energy (ha : 0 < a) (hv : a ≤ ‖v‖^2) :
    |⟪Y,Y⟫_ℝ| ≤ 2/a*2 := by
  exact scaled_overlap ha hv ((congrArg abs (scaled_pairing ha hv).1).trans_le (by norm_num))
end CausalEraseGatesRaiseLinearAttentionRecall
