/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Definitions
public import Mathlib.Order.Lattice.Nat

/-!
# Probability bounds and optimization over causal schedules
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real

open MeasureTheory

theorem spherical_probability (q : ℕ) [NeZero q] : IsProbabilityMeasure (spherical q) := by
  let _ : NeZero (volume : Measure (EuclideanSpace ℝ (Fin q))).toSphere :=
    ⟨Measure.toSphere_ne_zero _⟩
  unfold spherical
  infer_instance

theorem sampleLaw_probability (r d m : ℕ) [NeZero r] [NeZero d] :
    IsProbabilityMeasure (sampleLaw r d m) := by
  let _ := spherical_probability r
  let _ := spherical_probability d
  unfold sampleLaw
  infer_instance

variable {r d m : ℕ} {b : Bool}

theorem prob_bounds (hr : 2 ≤ r) (hd : 2 ≤ d) (g : Schedule r d m) :
    recallProb g ∈ Set.Icc (0 : ℝ) 1 := by
  let _ : NeZero r := ⟨by omega⟩
  let _ : NeZero d := ⟨by omega⟩
  let _ := sampleLaw_probability r d m
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

theorem strategies_nonempty (b : Bool) (r d m : ℕ) :
    {p : ℝ | ∃ g : Schedule r d m, Admissible b g ∧ p = recallProb g}.Nonempty :=
  ⟨_, fun _ _ => (0,0), fun _ =>
    ⟨measurable_const, fun _ => ⟨⟨le_rfl, zero_le_one⟩, fun _ => rfl⟩⟩, rfl⟩

theorem prob_le_sup (hr : 2 ≤ r) (hd : 2 ≤ d) {g : Schedule r d m}
    (hg : Admissible b g) : recallProb g ≤ supRecall b r d m := by
  refine le_csSup ⟨1, ?_⟩ ⟨g,hg,rfl⟩
  rintro p ⟨g',_,rfl⟩
  exact (prob_bounds hr hd g').2

theorem sup_bounds (hr : 2 ≤ r) (hd : 2 ≤ d) (b : Bool) (m : ℕ) :
    supRecall b r d m ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨_,g,hg,rfl⟩ := strategies_nonempty b r d m
  refine ⟨(prob_bounds hr hd g).1.trans (prob_le_sup hr hd hg),
    csSup_le (strategies_nonempty b r d m) ?_⟩
  rintro _ ⟨g',_,rfl⟩
  exact (prob_bounds hr hd g').2

theorem write_allowed {g : Schedule r d m} (hg : Admissible false g) (b : Bool) :
    Admissible b g :=
  fun t => ⟨(hg t).1, fun h => ⟨((hg t).2 h).1, fun _ => ((hg t).2 h).2 rfl⟩⟩

theorem write_le_sup (hr : 2 ≤ r) (hd : 2 ≤ d) (b : Bool) (m : ℕ) :
    supRecall false r d m ≤ supRecall b r d m := by
  refine csSup_le (strategies_nonempty false r d m) ?_
  rintro _ ⟨g,hg,rfl⟩
  exact prob_le_sup hr hd (write_allowed hg b)

/-- Use a strict margin so feasibility does not require attainment of a supremum. -/
theorem lower_feasible {x : ℝ}
    (h : 1 / 2 < sInf {p : ℝ | ∃ m : ℕ, 2 ≤ m ∧ (m : ℝ) ≤ x ∧ p = supRecall b r d m})
    (hr : 2 ≤ r) (hd : 2 ≤ d) (hx : 0 ≤ x) :
    ⌊x⌋₊ ∈ feasible b r d := by
  intro m hm hm'
  have l : 1 / 2 < supRecall b r d m := by
    refine h.trans_le (csInf_le ⟨0, ?_⟩ ⟨m,hm, (Nat.cast_le.mpr hm').trans (Nat.floor_le hx),rfl⟩)
    rintro _ ⟨k,_,_,rfl⟩
    exact (sup_bounds hr hd b k).1
  obtain ⟨_,⟨g,hg,rfl⟩,hg'⟩ := exists_lt_of_lt_csSup (strategies_nonempty b r d m) l
  exact ⟨g,hg,hg'.le⟩

/-- A uniform upper bound gives an actual greatest feasible integer. -/
theorem upper_maximum {x : ℝ}
    (h : sSup {p : ℝ | ∃ m : ℕ, 2 ≤ m ∧ x ≤ m ∧ p = supRecall b r d m} < 1 / 2)
    (hr : 2 ≤ r) (hd : 2 ≤ d) (hx : 2 ≤ x) :
    IsGreatest (feasible b r d) (capacity b r d) ∧ (capacity b r d : ℝ) ≤ x := by
  have u : ∀ k ∈ feasible b r d, (k : ℝ) ≤ x := by
    intro k hk
    by_contra! hc
    have h2 : 2 ≤ k := by exact_mod_cast hx.trans hc.le
    obtain ⟨g,hg,hp⟩ := hk k h2 le_rfl
    apply h.not_ge
    refine (hp.trans (prob_le_sup hr hd hg)).trans (le_csSup ⟨1, ?_⟩ ⟨k,h2,hc.le,rfl⟩)
    rintro _ ⟨j,_,_,rfl⟩
    exact (sup_bounds hr hd b j).2
  have hb : BddAbove (feasible b r d) :=
    ⟨⌊x⌋₊, fun k hk => Nat.le_floor (u k hk)⟩
  have hm : capacity b r d ∈ feasible b r d :=
    Nat.sSup_mem ⟨1, by intro m h1 h2; omega⟩ hb
  exact ⟨⟨hm, fun _ hk => le_csSup hb hk⟩, u _ hm⟩

end CausalEraseGatesRaiseLinearAttentionRecall
