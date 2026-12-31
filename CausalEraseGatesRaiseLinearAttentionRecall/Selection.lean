/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Capacity
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Uniformly approximating optimal probabilities by admissible schedules
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


/-- Choose by dimensions and load, so repeated dimension pairs receive the same schedule. -/
theorem select_schedules (erase : Bool) :
    ∃ G : ∀ a b m : ℕ, Schedule a b m,
      (∀ a b m, Admissible erase (G a b m)) ∧
      ∀ a b m, supRecall erase a b m - 1 / ((b : ℝ) + 1) < recallProb (G a b m) := by
  have h : ∀ a b m, ∃ g : Schedule a b m, Admissible erase g ∧
      supRecall erase a b m - 1 / ((b : ℝ) + 1) < recallProb g := by
    intro a b m
    obtain ⟨_, ⟨g,hg,rfl⟩, hp⟩ := exists_lt_of_lt_csSup (strategies_nonempty erase a b m)
      (sub_lt_self _ (show 0 < 1 / ((b : ℝ) + 1) by positivity))
    exact ⟨g,hg,hp⟩
  choose G hg hp using h
  exact ⟨G,hg,hp⟩

/-- The two versions of the uniform lower bound agree even without an optimizer. -/
theorem schedules_iff {r d : ℕ → ℕ} {l : ℕ → ℝ} {erase : Bool}
    (hd : Tendsto d atTop atTop) (dims : ∀ᶠ n in atTop, 2 ≤ r n ∧ 2 ≤ d n)
    (hl : Tendsto l atTop atTop) :
    (∃ G : ∀ a b m : ℕ, Schedule a b m,
        (∀ a b m, Admissible erase (G a b m)) ∧
        Tendsto (fun n => sInf {p : ℝ | ∃ m : ℕ, 2 ≤ m ∧
          (m : ℝ) ≤ l n ∧ p = recallProb (G (r n) (d n) m)}) atTop (𝓝 1)) ↔
    Tendsto (fun n => sInf {p : ℝ | ∃ m : ℕ, 2 ≤ m ∧
        (m : ℝ) ≤ l n ∧ p = supRecall erase (r n) (d n) m}) atTop (𝓝 1) := by
  constructor
  · rintro ⟨G,hg,h⟩
    exact optimal_lower dims hl hg h
  intro h
  obtain ⟨G,hg,hp⟩ := select_schedules erase
  have bound := h.sub ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hd)
  rw [sub_zero] at bound
  refine ⟨G,hg,tendsto_of_tendsto_of_tendsto_of_le_of_le' bound tendsto_const_nhds ?_ ?_⟩
  · filter_upwards [dims, hl.eventually_ge_atTop 2] with n hn hn'
    refine le_csInf ⟨_,2,le_rfl,by simpa using hn',rfl⟩ ?_
    rintro _ ⟨m,hm,hm',rfl⟩
    refine le_trans (sub_le_sub (csInf_le ⟨0, ?_⟩ ⟨m,hm,hm',rfl⟩) le_rfl) (hp _ _ _).le
    rintro _ ⟨k,_,_,rfl⟩
    exact (sup_bounds hn.1 hn.2 erase k).1
  filter_upwards [dims, hl.eventually_ge_atTop 2] with n hn hn'
  refine le_trans (csInf_le ⟨0, ?_⟩ ⟨2,le_rfl,by simpa using hn',rfl⟩)
    (prob_bounds hn.1 hn.2 _).2
  rintro _ ⟨k,_,_,rfl⟩
  exact (prob_bounds hn.1 hn.2 _).1

end CausalEraseGatesRaiseLinearAttentionRecall
