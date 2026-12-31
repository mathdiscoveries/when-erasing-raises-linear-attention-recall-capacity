/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.GateVector

/-!
# Restoring one omitted value in a pair of adjoint readouts
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix
open scoped InnerProductSpace RealInnerProductSpace
variable {r d : ℕ} {u v x y k : EuclideanSpace ℝ (Fin d)}
  {w z R W A C Z : ℝ}

/-- Group the last two terms in (3.10) by retaining the full first
readout in the correction for the second one. -/
theorem projected_pair (hu : u = x + w • k) (hv : v = y + (w*z) • k)
    (hk : ‖k‖ ≤ 1) (hw : |w| ≤ W) (hz : |z| ≤ R)
    (ha : |⟪k,y⟫_ℝ| ≤ A) (hc : ‖u‖ ≤ C) (he : |⟪x,y⟫_ℝ| ≤ Z) :
    |⟪u,v⟫_ℝ| ≤ Z + W*A + W*R*C := by
  have h : ⟪u,v⟫_ℝ = ⟪x,y⟫_ℝ + w*⟪k,y⟫_ℝ + w*z*⟪u,k⟫_ℝ := by
    rw [hv,inner_add_right,real_inner_smul_right,hu,inner_add_left,real_inner_smul_left]
  rw [h]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add he ?_)) ?_)
  · rw [abs_mul]
    exact mul_le_mul hw ha (abs_nonneg _) ((abs_nonneg _).trans hw)
  rw [abs_mul,abs_mul]
  exact mul_le_mul (mul_le_mul hw hz (abs_nonneg _) ((abs_nonneg _).trans hw))
    ((abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hk).trans hc))
    (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans hw) ((abs_nonneg _).trans hz))

theorem projected_floor (hu : u = x + w • k) (hk : ‖k‖ ≤ 1) (hw : |w| ≤ W)
    {a : ℝ} (he : (√a + W)^2 ≤ ‖x‖^2) : a ≤ ‖u‖^2 := by
  have h := Real.sqrt_le_sqrt he
  rw [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) ((abs_nonneg _).trans hw)),
    Real.sqrt_sq (norm_nonneg _)] at h
  have hg : ‖w • k‖ ≤ W := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) hk).trans hw
  have hh := norm_sub_le u (w • k)
  rw [show u - w • k = x by rw [hu,add_sub_cancel_right]] at hh
  exact (Real.sqrt_le_iff.mp (show √a ≤ ‖u‖ by linarith)).2
end CausalEraseGatesRaiseLinearAttentionRecall
