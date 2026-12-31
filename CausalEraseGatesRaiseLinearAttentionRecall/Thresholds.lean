/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.LoadLimit
public import CausalEraseGatesRaiseLinearAttentionRecall.Converse
public import CausalEraseGatesRaiseLinearAttentionRecall.Consequences
public import CausalEraseGatesRaiseLinearAttentionRecall.Selection
public import CausalEraseGatesRaiseLinearAttentionRecall.Separation

/-!
# Uniform thresholds, capacity bounds and the erasure dichotomy
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


/-- Half-probability capacities have eventual maxima, with the sharp
write-only asymptotic, two-sided erasure bounds and exact asymptotic
through the quadratic boundary. -/
theorem capacity_bounds
    (ε : ℝ) (hε : ε ∈ Set.Ioo 0 1)
    (r d : ℕ → ℕ) (hd_inf : Tendsto d atTop atTop)
    (hpoly : ∀ n, (d n : ℝ) ^ ε ≤ (r n : ℝ) ∧ (r n : ℝ) ≤ (d n : ℝ) ^ (1 / ε)) :
    Tendsto (fun n => Real.log ((r n : ℝ) * d n) / (min (r n) (d n) : ℕ)) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, ∀ erase : Bool, IsGreatest (feasible erase (r n) (d n))
      (capacity erase (r n) (d n))) ∧
    Tendsto (fun n => (capacity false (r n) (d n) : ℝ) / M_write (r n) (d n)) atTop (𝓝 1) ∧
    (∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      (1 - δ) * M_low (r n) (d n) ≤ (capacity true (r n) (d n) : ℝ) ∧
      (capacity true (r n) (d n) : ℝ) ≤ (1 + δ) * M_up (r n) (d n)) ∧
    ((∀ᶠ n in atTop, r n ≤ d n ^ 2) →
      Tendsto (fun n => (capacity true (r n) (d n) : ℝ) / M_up (r n) (d n))
        atTop (𝓝 1)) := by
  exact from_thresholds ε hε r d hd_inf hpoly
    (lower_limit hε hd_inf hpoly false) (upper_limit hε hd_inf hpoly false)
    (lower_limit hε hd_inf hpoly true) (upper_limit hε hd_inf hpoly true)

/-- Uniform thresholds and the three regimes of the capacity ratio.
The infima and suprema range over integer loads and the schedule
supremum is taken separately at each load. -/
theorem causal_linear_attention_erasure_dichotomy
    (ε : ℝ) (hε : ε ∈ Set.Ioo 0 1)
    (r d : ℕ → ℕ) (hd_inf : Tendsto d atTop atTop)
    (hpoly : ∀ n, (d n : ℝ) ^ ε ≤ (r n : ℝ) ∧ (r n : ℝ) ≤ (d n : ℝ) ^ (1 / ε)) :
    (∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun n => sInf {p : ℝ | ∃ m : ℕ, 2 ≤ m ∧
        (m : ℝ) ≤ (1 - δ) * M_write (r n) (d n) ∧ p = supRecall false (r n) (d n) m})
        atTop (𝓝 1)) ∧
    (∀ δ : ℝ, 0 < δ →
      Tendsto (fun n => sSup {p : ℝ | ∃ m : ℕ, 2 ≤ m ∧
        (1 + δ) * M_write (r n) (d n) ≤ m ∧ p = supRecall false (r n) (d n) m})
        atTop (𝓝 0)) ∧
    (∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun n => sInf {p : ℝ | ∃ m : ℕ, 2 ≤ m ∧
        (m : ℝ) ≤ (1 - δ) * M_low (r n) (d n) ∧ p = supRecall true (r n) (d n) m})
        atTop (𝓝 1)) ∧
    (∀ δ : ℝ, 0 < δ →
      Tendsto (fun n => sSup {p : ℝ | ∃ m : ℕ, 2 ≤ m ∧
        (1 + δ) * M_up (r n) (d n) ≤ m ∧ p = supRecall true (r n) (d n) m})
        atTop (𝓝 0)) ∧
    (∀ ρ : ℝ, 0 < ρ →
      Tendsto (fun n => Real.log (r n : ℝ) / Real.log (d n : ℝ)) atTop (𝓝 ρ) →
      (ρ ≤ 1 → Tendsto (fun n =>
        (capacity true (r n) (d n) : ℝ) / capacity false (r n) (d n)) atTop (𝓝 1)) ∧
      (1 < ρ ∧ ρ ≤ 2 → Tendsto (fun n =>
        (capacity true (r n) (d n) : ℝ) / capacity false (r n) (d n))
        atTop (𝓝 ((3 * ρ + 2) / (2 * ρ + 3)))) ∧
      (2 < ρ → ∀ L : ℝ, MapClusterPt L atTop (fun n =>
        (capacity true (r n) (d n) : ℝ) / capacity false (r n) (d n)) →
        (3 * ρ + 2) / (3 * ρ + 1) ≤ L ∧ L ≤ (3 * ρ + 2) / (2 * ρ + 3))) := by
  refine ⟨lower_limit hε hd_inf hpoly false, upper_limit hε hd_inf hpoly false,
    lower_limit hε hd_inf hpoly true, upper_limit hε hd_inf hpoly true, ?_⟩
  intro ρ hρ h
  obtain ⟨_,_,w,c,_⟩ := capacity_bounds ε hε r d hd_inf hpoly
  exact (separation hd_inf (growing_dims hε hd_inf hpoly) w c hρ h).1

/-- Actual schedules indexed by dimensions and load realize the two uniform
lower bounds of the paper's Theorem 2, stated for schedules in its Theorem 3,
for each fixed slack. -/
theorem achieving_schedules
    (ε : ℝ) (hε : ε ∈ Set.Ioo 0 1)
    (r d : ℕ → ℕ) (hd_inf : Tendsto d atTop atTop)
    (hpoly : ∀ n, (d n : ℝ) ^ ε ≤ (r n : ℝ) ∧ (r n : ℝ) ≤ (d n : ℝ) ^ (1 / ε)) :
    ∀ erase : Bool, ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      ∃ G : ∀ a b m : ℕ, Schedule a b m,
        (∀ a b m, Admissible erase (G a b m)) ∧
        Tendsto (fun n => sInf {p : ℝ | ∃ m : ℕ, 2 ≤ m ∧
          (m : ℝ) ≤ (1 - δ) * (if erase then M_low else M_write) (r n) (d n) ∧
          p = recallProb (G (r n) (d n) m)}) atTop (𝓝 1) := by
  intro erase δ hδ
  have dims := growing_dims hε hd_inf hpoly
  exact (schedules_iff hd_inf dims (cutoff_grows hd_inf dims erase hδ.2)).mpr
    (lower_limit hε hd_inf hpoly erase δ hδ)

/-- A fixed multiplicative gain eventually holds exactly above exponent one.
Above exponent two the lower endpoint itself is strictly greater than one. -/
theorem strict_gain
    (ε : ℝ) (hε : ε ∈ Set.Ioo 0 1)
    (r d : ℕ → ℕ) (hd_inf : Tendsto d atTop atTop)
    (hpoly : ∀ n, (d n : ℝ) ^ ε ≤ (r n : ℝ) ∧ (r n : ℝ) ≤ (d n : ℝ) ^ (1 / ε)) :
    ∀ ρ : ℝ, 0 < ρ →
      Tendsto (fun n => Real.log (r n : ℝ) / Real.log (d n : ℝ)) atTop (𝓝 ρ) →
      ((∃ c : ℝ, 1 < c ∧ ∀ᶠ n in atTop,
        c ≤ (capacity true (r n) (d n) : ℝ) / capacity false (r n) (d n)) ↔ 1 < ρ) ∧
      (2 < ρ → 1 < (3 * ρ + 2) / (3 * ρ + 1)) := by
  intro ρ hρ h
  obtain ⟨_,_,w,c,_⟩ := capacity_bounds ε hε r d hd_inf hpoly
  exact (separation hd_inf (growing_dims hε hd_inf hpoly) w c hρ h).2

/-- Above the proposed ceiling by any fixed fraction in (0,0.92), the
supremum tends to one for both classes of schedules. -/
theorem proposed_ceiling_fails
    (ε : ℝ) (hε : ε ∈ Set.Ioo 0 1)
    (r d : ℕ → ℕ) (hd_inf : Tendsto d atTop atTop)
    (hpoly : ∀ n, (d n : ℝ) ^ ε ≤ (r n : ℝ) ∧ (r n : ℝ) ≤ (d n : ℝ) ^ (1 / ε)) :
    ∀ δ ∈ Set.Ioo (0 : ℝ) 0.92, ∀ erase : Bool,
      Tendsto (fun n => sSup {p : ℝ | ∃ m : ℕ, 2 ≤ m ∧
        (1 + δ) * M_causal (r n) (d n) ≤ m ∧ p = supRecall erase (r n) (d n) m})
        atTop (𝓝 1) := by
  exact refute_ceiling hd_inf (growing_dims hε hd_inf hpoly)
    (lower_limit hε hd_inf hpoly false)
end CausalEraseGatesRaiseLinearAttentionRecall
