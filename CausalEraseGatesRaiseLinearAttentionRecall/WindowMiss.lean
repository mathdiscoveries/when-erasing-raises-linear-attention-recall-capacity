/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Resample
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Independent trials in a late window after the prefix has been exposed
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
variable {ι α : Type} [Fintype ι] [MeasurableSpace α]

theorem all_miss (μ : Measure α) [IsProbabilityMeasure μ] (J : Finset ι)
    {E : Set α} (h : MeasurableSet E) {p : ℝ} (hp : p ≤ μ.real E) :
    (Measure.pi fun _ : ι => μ).real {x | ∀ i ∈ J, x i ∉ E} ≤
      Real.exp (-(J.card:ℝ)*p) := by
  change (Measure.pi fun _ : ι => μ).real ((J : Set ι).pi fun _ => Eᶜ) ≤ _
  rw [measureReal_def,Measure.pi_pi_finset,Finset.prod_const,ENNReal.toReal_pow,
    show -(J.card:ℝ)*p = J.card*(-p) by ring,Real.exp_nat_mul]
  apply pow_le_pow_left₀ ENNReal.toReal_nonneg _ J.card
  change μ.real Eᶜ ≤ _
  rw [probReal_compl_eq_one_sub h]
  linarith [Real.add_one_le_exp (-p)]

/-- A measurable failure event may impose further restrictions on the prefix. -/
theorem window_miss [DecidableEq ι] (μ : Measure α) [IsProbabilityMeasure μ] (J : Finset ι)
    {F : Set (ι → α)} (h : MeasurableSet F) {p : ℝ}
    (hs : ∀ z : ι → α, (∀ x : ι → α, (fun i => if i ∈ J then x i else z i) ∉ F) ∨
      ∃ E : Set α, MeasurableSet E ∧ p ≤ μ.real E ∧ ∀ x : ι → α,
        (fun i => if i ∈ J then x i else z i) ∈ F → ∀ i ∈ J, x i ∉ E) :
    (Measure.pi fun _ : ι => μ).real F ≤ Real.exp (-(J.card:ℝ)*p) := by
  apply section_bound μ Jᶜ h (by positivity)
  intro z
  simp only [Finset.mem_compl,ite_not]
  rcases hs z with hz | ⟨E,hE,hp,hx⟩
  · simp [hz,(Real.exp_pos _).le]
  exact (measureReal_mono (fun x h' => hx x h') (measure_ne_top _ _)).trans
    (all_miss μ J hE hp)

theorem hit_minimum {N q p b c : ℝ} (hn : 0 < N) (hq : 0 < q)
    (hp : 0 < p) (hb : 0 < b) (hc : 2*c*q ≤ N*p) (hc' : 2*c*b ≤ p^2) :
    c ≤ N*p/(q+N*b/p) := by
  apply (le_div_iff₀ (by positivity)).mpr
  have h : 2*c*(N*b/p) ≤ N*p := by
    rw [← mul_div_assoc,div_le_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_left hc' hn.le]
  linarith

end CausalEraseGatesRaiseLinearAttentionRecall
