/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.CapLower

/-!
# Moderate deviations of uniform spherical caps
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

/-- The dimension and threshold may vary jointly. The starting index is uniform in the pole. -/
theorem cap_moderate {q : ℕ → ℕ} {s : ℕ → ℝ} (hq : Tendsto q atTop atTop)
    (hs : Tendsto s atTop (𝓝 0))
    (hz : Tendsto (fun n => s n * √(q n : ℝ)) atTop atTop)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ u : Direction (q n),
      Real.exp (-((1+δ)*((q n:ℝ)*(s n)^2/2))) ≤
        (spherical (q n)).real {x | s n ≤ ⟪u.val,x.val⟫_ℝ} := by
  let a := min 1 (δ/8)
  have ha : 0 < a := lt_min zero_lt_one (by positivity)
  have he : (1+2*a)^2 ≤ 1+δ := by
    have h₁ : a ≤ 1 := min_le_left _ _
    have h₂ : a ≤ δ/8 := min_le_right _ _
    nlinarith
  have H := (hs.pow 2).const_mul ((1+a)^4)
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at H
  have J := ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hz).const_mul_atTop
    (show 0 < a^2/2 by positivity)
  filter_upwards [hq.eventually_gt_atTop 0,hz.eventually_gt_atTop 0,
    H.eventually (gt_mem_nhds (show 0 < a^2 by positivity)),J.eventually_ge_atTop 4]
    with n hn hn' h₁ h₂
  intro u
  let _ : NeZero (q n) := ⟨hn.ne'⟩
  have hp : 0 ≤ s n := by
    by_contra! h
    exact hn'.not_ge (mul_nonpos_of_nonpos_of_nonneg h.le (Real.sqrt_nonneg _))
  have hlarge : 4 ≤ a^2*((q n:ℝ)*(s n)^2/2) := by
    change 4 ≤ a^2/2*(s n * √(q n:ℝ))^2 at h₂
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h₂
    linarith
  refine le_trans (Real.exp_le_exp.mpr ?_) (cap_lower u ha.le hp h₁.le hlarge)
  exact neg_le_neg (mul_le_mul_of_nonneg_right he (by positivity))

end CausalEraseGatesRaiseLinearAttentionRecall
