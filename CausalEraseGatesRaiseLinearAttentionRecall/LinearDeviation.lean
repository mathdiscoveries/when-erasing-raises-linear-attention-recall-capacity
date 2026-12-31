/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.PSDTail

/-!
# Spherical estimates with thresholds expressed through squared lengths
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
variable {q : ℕ} [NeZero q]
local notation "V" => EuclideanSpace ℝ (Fin q)

theorem deviation_upper (x : V) {a b : ℝ} (ha : 0 < a)
    (h : 2 * ‖x‖^2 * b ≤ (q:ℝ) * a^2) :
    (spherical q).real {z | a ≤ ⟪x,z.val⟫_ℝ} ≤ Real.exp (-b) := by
  let _ := spherical_probability q
  by_cases hx : x = 0
  · simp [hx,ha.not_ge]
    exact (Real.exp_pos _).le
  have hn := norm_pos_iff.mpr hx
  obtain ⟨u,hu⟩ := unit_factor x
  refine le_trans (measureReal_mono ?_) ((cap_upper u (div_nonneg ha.le hn.le)).trans
    (Real.exp_le_exp.mpr ?_))
  · intro z hz
    apply (div_le_iff₀' hn).mpr
    rwa [← real_inner_smul_left,hu]
  field_simp
  linarith

theorem deviation_lower (x : V) {a b : ℝ} (ha : 0 < a)
    (h : 2 * ‖x‖^2 * b ≤ (q:ℝ) * a^2) :
    (spherical q).real {z | ⟪x,z.val⟫_ℝ ≤ -a} ≤ Real.exp (-b) := by
  let _ := spherical_probability q
  refine le_trans (measureReal_mono ?_) (deviation_upper (-x) ha (by rwa [norm_neg] :
    2 * ‖-x‖^2 * b ≤ (q:ℝ) * a^2))
  intro z hz
  change ⟪x,z.val⟫_ℝ ≤ -a at hz
  change a ≤ ⟪-x,z.val⟫_ℝ
  rw [inner_neg_left]
  linarith

theorem deviation_abs (x : V) {a b : ℝ} (ha : 0 < a)
    (h : 2 * ‖x‖^2 * b ≤ (q:ℝ) * a^2) :
    (spherical q).real {z | a ≤ |⟪x,z.val⟫_ℝ|} ≤ 2 * Real.exp (-b) := by
  let _ := spherical_probability q
  rw [two_mul]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    (add_le_add (deviation_upper x ha h) (deviation_lower x ha h)))
  intro z hz
  change a ≤ |⟪x,z.val⟫_ℝ| at hz
  rcases le_abs.mp hz with hz | hz
  · exact Or.inl hz
  · exact Or.inr (by change ⟪x,z.val⟫_ℝ ≤ -a; linarith)

end CausalEraseGatesRaiseLinearAttentionRecall
