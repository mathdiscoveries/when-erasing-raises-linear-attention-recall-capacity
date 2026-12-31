/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Scales
public import CausalEraseGatesRaiseLinearAttentionRecall.ListTails

/-!
# Aspect ratios, repair lengths and common load inequalities for both modes
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


variable {r d : ℕ} {μ ε δ : ℝ}

/-- Translate the two polynomial hypotheses into powers of the product. -/
theorem side_powers (hr : 2 ≤ r) (hd : 2 ≤ d) (hε : ε ∈ Set.Ioo (0:ℝ) 1)
    (hp : (d:ℝ)^ε ≤ r ∧ (r:ℝ) ≤ (d:ℝ)^(1/ε)) :
    ((r:ℝ)*d)^(ε/(1+ε)) ≤ min (r:ℝ) d := by
  have he := hε.1
  have h := log_le_log (by positivity) hp.1
  have k := log_le_log (by positivity) hp.2
  rw [log_rpow (by positivity)] at h k
  rw [one_div, inv_mul_eq_div, le_div_iff₀ he] at k
  rw [le_min_iff, ← log_le_log_iff (by positivity) (by positivity),
    ← log_le_log_iff (by positivity : 0 < ((r:ℝ)*d)^(ε/(1+ε))) (by positivity : 0 < (d:ℝ)),
    log_rpow (by positivity), log_mul (by positivity) (by positivity),div_mul_eq_mul_div]
  constructor <;> rw [div_le_iff₀ (by positivity)] <;> linarith

/-- In mode E we take the larger of d and r/d under the square root. -/
theorem mode_size (hr : 2 ≤ r) (hd : 2 ≤ d) (erase : Bool)
    (hμ : μ = √(if erase ∧ d < r then max (d:ℝ) ((r:ℝ)/d) else (r:ℝ))) :
    1 < μ ∧ min (r:ℝ) d ≤ μ^2 ∧ μ^2 ≤ r ∧
    (if erase then M_low else M_write) r d =
      (r:ℝ)*d / (2*(log ((r:ℝ)*d) + log μ)) := by
  have hr' : (1:ℝ) < r := by exact_mod_cast (show 1 < r from hr)
  have hd' : (1:ℝ) < d := by exact_mod_cast (show 1 < d from hd)
  have hw : M_write r d = (r:ℝ)*d / (2*(log ((r:ℝ)*d) + log √(r:ℝ))) := by
    rw [log_sqrt (by positivity), M_write]
    ring
  have H : 1 < √(r:ℝ) := by
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (r:ℝ)),Real.sqrt_nonneg (r:ℝ)]
  subst μ
  cases erase
  · simp only [Bool.false_eq_true,false_and,ite_false,Real.sq_sqrt (by positivity : 0 ≤ (r:ℝ))]
    exact ⟨H,min_le_left _ _,le_rfl,hw⟩
  by_cases h : d < r
  · have hm : (1:ℝ) < max (d:ℝ) ((r:ℝ)/d) := lt_of_lt_of_le hd' (le_max_left _ _)
    have hl : log (max (d:ℝ) ((r:ℝ)/d)) = max (log d) (log ((r:ℝ)/d)) := by
      rcases le_total (d:ℝ) ((r:ℝ)/d) with h'|h'
      · rw [max_eq_right h',max_eq_right (log_le_log (by positivity) h')]
      rw [max_eq_left h',max_eq_left (log_le_log (by positivity) h')]
    simp only [h,true_and,ite_true]
    have hn : 0 ≤ max (d:ℝ) ((r:ℝ)/d) := by linarith
    rw [Real.sq_sqrt hn,log_sqrt hn,hl]
    refine ⟨?_,(min_le_right _ _).trans (le_max_left _ _),max_le ?_ ?_,?_⟩
    · nlinarith [Real.sq_sqrt hn,Real.sqrt_nonneg (max (d:ℝ) ((r:ℝ)/d))]
    · exact_mod_cast h.le
    · exact div_le_self (by positivity) hd'.le
    · rw [M_low, ite_eq_right (not_le.mpr h)]
      ring
  simp only [h,and_false,ite_false,ite_true,Real.sq_sqrt (by positivity : 0 ≤ (r:ℝ))]
  refine ⟨H,min_le_left _ _,le_rfl,?_⟩
  rw [← hw, M_low,M_write,ite_eq_left (le_of_not_gt h)]

theorem mode_load (hr : 2 ≤ r) (hd : 2 ≤ d) (erase : Bool) {m : ℕ}
    (hμ : μ = √(if erase ∧ d < r then max (d:ℝ) ((r:ℝ)/d) else (r:ℝ)))
    (hδ : 0 < δ) (hm : (m:ℝ) ≤ (1-δ)*(if erase then M_low else M_write) r d) :
    0 < log ((r:ℝ)*d) ∧ 0 < log μ ∧
    2*m*(log ((r:ℝ)*d) + log μ) ≤ (1-δ)*r*d ∧
    2*m*log ((r:ℝ)*d) ≤ (r:ℝ)*d := by
  obtain ⟨h,_,_,e⟩ := mode_size hr hd erase hμ
  have hl : 0 < log ((r:ℝ)*d) := by
    rw [log_mul (by positivity) (by positivity)]
    exact add_pos (dim_log_pos hr) (dim_log_pos hd)
  have ht := log_pos h
  rw [e,← mul_div_assoc,le_div_iff₀ (by positivity)] at hm
  refine ⟨hl,ht,by linarith,?_⟩
  linarith [show 0 ≤ δ*r*d by positivity, show 0 ≤ (m:ℝ)*log μ by positivity]

end CausalEraseGatesRaiseLinearAttentionRecall
