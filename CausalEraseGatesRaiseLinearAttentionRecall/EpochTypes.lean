/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.EpochBounds

/-!
# Admissible epoch types and the eventual numerical conditions for rounding
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


variable {r d : ℕ} {δ c μ ε : ℝ}

/-- The dimension hypotheses make the initial epoch long enough for a write correction. -/
theorem initial_write (hr : 2 ≤ r) (hd : 2 ≤ d) (hε : ε ∈ Set.Ioo (0:ℝ) 1)
    (hp : (d:ℝ)^ε ≤ r ∧ (r:ℝ) ≤ (d:ℝ)^(1/ε))
    (hμ : 1 < μ) (hc : 0 < c) (hc' : c ≤ ε/(1+ε)/10)
    {Q : ℝ} (he : Q = r*(d:ℝ)) (hL : 20*log Q ≤ Q^c)
    {m : ℕ} (hm : Q/(10*log Q) < m) (hu : (m:ℝ) ≤ Q) :
    (r:ℝ)/μ ≤ (⌈(m:ℝ)*Q^(-c/8)⌉₊ : ℝ) := by
  have hQ : 1 < Q := by
    rw [he]
    exact one_lt_mul_of_lt_of_le (by exact_mod_cast (show 1 < r from hr))
      (by exact_mod_cast (show 1 ≤ d by omega))
  obtain ⟨hl,_,_⟩ := first_epoch hQ hc hL hm hu
  have hs : Q^(9*c/8) ≤ (d:ℝ) := by
    have ht := (side_powers hr hd hε hp).trans (min_le_right _ _)
    rw [← he] at ht
    exact (rpow_le_rpow_of_exponent_le hQ.le (by linarith)).trans ht
  have hh : (r:ℝ) ≤ Q^(1-9*c/8) := by
    rw [rpow_sub (by linarith : 0 < Q),rpow_one,le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)).trans_eq he.symm
  exact (div_le_self (Nat.cast_nonneg r) hμ.le).trans
    ((by linarith [Nat.cast_nonneg (α := ℝ) r] : (r:ℝ) ≤ (m:ℝ)*Q^(-c/8)).trans (Nat.le_ceil _))

/-- Section 3.1, display (3.4). An epoch shorter than the write cutoff must be in mode E. -/
theorem short_epoch (hr : 2 ≤ r) (hd : 2 ≤ d) (erase : Bool)
    (hμ : μ = √(if erase ∧ d < r then max (d:ℝ) ((r:ℝ)/d) else (r:ℝ)))
    {T Q : ℝ} (hQ : 1 ≤ Q) (hδ : 0 < δ) (hT : μ*Q^(δ/6) ≤ T)
    (hs : T < (r:ℝ)/μ) :
    erase ∧ d < r ∧ (d:ℝ) ≤ μ^2 ∧ (r:ℝ)/d ≤ μ^2 ∧ (r:ℝ)/μ ≤ (r:ℝ)/√d := by
  have h := (mode_size hr hd erase hμ).1
  have hm : 0 < μ := by linarith
  have he : erase ∧ d < r := by
    by_contra hn
    rw [ite_eq_right hn] at hμ
    have ht : μ ≤ T := (le_mul_of_one_le_right hm.le
      (one_le_rpow hQ (by positivity : 0 ≤ δ/6))).trans hT
    have hsq : μ^2 = r := by rw [hμ,sq_sqrt (by positivity)]
    rw [lt_div_iff₀ hm] at hs
    nlinarith
  rw [ite_eq_left he] at hμ
  have hsq : μ^2 = max (d:ℝ) ((r:ℝ)/d) := by rw [hμ,sq_sqrt (by positivity)]
  rw [hsq]
  refine ⟨he.1,he.2,le_max_left _ _,le_max_right _ _,?_⟩
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    ((Real.sqrt_le_iff).mpr ⟨hm.le,by rw [hsq]; exact le_max_left _ _⟩)

/-- For fixed positive c and fixed epoch count, the logarithmic and count cutoffs are eventual. -/
theorem epoch_conditions (hc : 0 < c) (N : ℕ) :
    ∀ᶠ Q : ℝ in atTop, 20*log Q ≤ Q^c ∧ 2*((N:ℝ)+1) ≤ Q^(c/16) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (isLittleO_log_rpow_atTop hc).tendsto_div_nhds_zero.eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/20)),
    (tendsto_rpow_atTop (by positivity : 0 < c/16)).eventually_ge_atTop (2*((N:ℝ)+1))]
    with Q hQ h h'
  change log Q / Q^c < 1/20 at h
  rw [div_lt_iff₀ (by positivity)] at h
  exact ⟨by linarith,h'⟩

end CausalEraseGatesRaiseLinearAttentionRecall
