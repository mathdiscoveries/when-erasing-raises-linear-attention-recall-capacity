/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Definitions
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Thresholds in logarithmic coordinates

Section 5 compares the penalties and computes the gain. The maximum of
the smaller logarithm and the log difference works on both sides of r = d.
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real

theorem penalties {r d : ℕ} (hr : 2 ≤ r) (hd : 2 ≤ d) :
    M_write r d = (r : ℝ) * d / (3 * log r + 2 * log d) ∧
    M_low r d = (r : ℝ) * d / (2 * (log r + log d) +
      max (min (log r) (log d)) (log r - log d)) ∧
    M_up r d = (r : ℝ) * d / (2 * (log r + log d) + min (log r) (log d)) := by
  have h : (1 : ℝ) < r := by exact_mod_cast (show 1 < r from hr)
  have k : (1 : ℝ) < d := by exact_mod_cast (show 1 < d from hd)
  have a := log_pos h
  have b := log_pos k
  unfold M_write M_up M_low
  rw [log_mul (by linarith) (by linarith), log_div (by linarith) (by linarith)]
  refine ⟨by ring, ?_⟩
  split
  · next hrd =>
      have e : log r ≤ log d := log_le_log (by linarith) (by exact_mod_cast hrd)
      rw [min_eq_left hrd, min_eq_left e, max_eq_left (by linarith)]
      exact ⟨rfl,rfl⟩
  · next hrd =>
      have e : log d ≤ log r := log_le_log (by linarith) (by exact_mod_cast le_of_not_ge hrd)
      rw [min_eq_right (le_of_not_ge hrd), min_eq_right e]
      exact ⟨rfl,rfl⟩

theorem dim_log_pos {r : ℕ} (hr : 2 ≤ r) : 0 < log r :=
  log_pos (by exact_mod_cast (show 1 < r from hr))

theorem baseline_identity (r d : ℕ) :
    (r : ℝ) * d / (3 * log ((r : ℝ) * d)) = 4 / (3 * log 2) * M_causal r d := by
  have h : log 2 ≠ 0 := (log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  unfold M_causal
  rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv _ (log _)]
  field_simp

/-- Ordering, coincidences and strict separation of the scales, including
the quantitative comparison with the proposed ceiling. -/
theorem scale_comparisons (r d : ℕ) (hr : 2 ≤ r) (hd : 2 ≤ d) :
    M_write r d ≤ M_low r d ∧ M_low r d ≤ M_up r d ∧
    (r ≤ d ^ 2 → M_low r d = M_up r d) ∧
    (r ≤ d → M_write r d = M_low r d ∧ M_low r d = M_up r d) ∧
    (d < r → M_write r d < M_low r d) ∧
    (d ^ 2 < r → M_low r d =
      (r : ℝ) * d / (2 * Real.log ((r : ℝ) * d) + Real.log ((r : ℝ) / d))) ∧
    M_write r d > (r : ℝ) * d / (3 * Real.log ((r : ℝ) * d)) ∧
    (r : ℝ) * d / (3 * Real.log ((r : ℝ) * d)) = 4 / (3 * Real.log 2) * M_causal r d ∧
    1.923 < 4 / (3 * Real.log 2) ∧ 4 / (3 * Real.log 2) < 1.924 := by
  have a := dim_log_pos hr
  have b := dim_log_pos hd
  have h : 0 < (r : ℝ) := by positivity
  have k : 0 < (d : ℝ) := by positivity
  have q := mul_pos h k
  have c : 0 < min (log r) (log d) := lt_min a b
  have z := min_le_left (log r) (log d)
  have z' : max (min (log r) (log d)) (log r - log d) ≤ log r :=
    max_le z (by linarith)
  have L := log_pos (by norm_num : (1 : ℝ) < 2)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, baseline_identity r d, ?_, ?_⟩
  · rw [(penalties hr hd).1, (penalties hr hd).2.1]
    exact div_le_div_of_nonneg_left q.le (by positivity) (by linarith)
  · rw [(penalties hr hd).2.1, (penalties hr hd).2.2]
    exact div_le_div_of_nonneg_left q.le (by positivity) (by gcongr; exact le_max_left _ _)
  · intro hsq
    have e : log r ≤ log ((d : ℝ) ^ 2) := log_le_log h (by exact_mod_cast hsq)
    rw [log_pow] at e
    norm_num at e
    rw [(penalties hr hd).2.1, (penalties hr hd).2.2,
      max_eq_left (le_min (by linarith) (by linarith))]
  · intro hrd
    simp [M_write, M_low, M_up, hrd]
  · intro hdr
    have e : log d < log r := log_lt_log k (by exact_mod_cast hdr)
    have z'' : max (min (log r) (log d)) (log r - log d) < log r :=
      max_lt (lt_of_le_of_lt (min_le_right _ _) e) (by linarith)
    rw [(penalties hr hd).1, (penalties hr hd).2.1]
    exact div_lt_div_of_pos_left q (by positivity) (by linarith)
  · intro hsq
    have e : log ((d : ℝ) ^ 2) < log r := log_lt_log (by positivity) (by exact_mod_cast hsq)
    rw [log_pow] at e
    norm_num at e
    have t : ¬r ≤ d := by nlinarith
    rw [M_low, ite_eq_right t, log_div h.ne' k.ne', max_eq_right (by linarith)]
  · rw [(penalties hr hd).1, log_mul h.ne' k.ne']
    exact div_lt_div_of_pos_left q (by positivity) (by linarith)
  · rw [lt_div_iff₀ (by positivity)]
    linarith [log_two_lt_d9]
  · rw [div_lt_iff₀ (by positivity)]
    linarith [log_two_gt_d9]

/-- The explicit gain curve increases from one to eight sevenths
on the interval from the linear to the quadratic boundary. -/
theorem gain_curve :
    StrictMonoOn (fun x : ℝ => (3 * x + 2) / (2 * x + 3)) (Set.Icc 1 2) ∧
    (∀ x ∈ Set.Ioc (1 : ℝ) 2, 1 < (3 * x + 2) / (2 * x + 3) ∧
      (3 * x + 2) / (2 * x + 3) ≤ 8 / 7) ∧
    (3 * (2 : ℝ) + 2) / (2 * 2 + 3) = 8 / 7 := by
  have h : StrictMonoOn (fun x : ℝ => (3*x+2)/(2*x+3)) (Set.Icc 1 2) := by
    intro x hx y hy hxy
    apply (div_lt_div_iff₀ (by linarith [hx.1]) (by linarith [hy.1])).2
    nlinarith
  refine ⟨h, ?_, by norm_num⟩
  intro x hx
  have hx' : x ∈ Set.Icc (1 : ℝ) 2 := ⟨hx.1.le,hx.2⟩
  have l := h (show (1 : ℝ) ∈ Set.Icc 1 2 by norm_num) hx' hx.1
  have u := h.monotoneOn hx' (show (2 : ℝ) ∈ Set.Icc 1 2 by norm_num) hx.2
  norm_num at l u
  exact ⟨l,u⟩

end CausalEraseGatesRaiseLinearAttentionRecall
