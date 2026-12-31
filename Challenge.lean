/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Causal scalar gates and strict recall

Time runs from zero through `m - 1`. A gate has access to all pairs up to and
including the one being stored. The two schedule classes use the same memory
update and the same law of the inputs.
-/

@[expose] public section
noncomputable section
namespace CausalEraseGatesRaiseLinearAttentionRecall

open MeasureTheory Filter Topology Matrix

/-- Unit vectors with the induced Borel space of real Euclidean space. -/
abbrev Direction (q : ℕ) := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin q)) 1)

/-- An ordered sample of keys of dimension `d` and values of dimension `r`. -/
abbrev Sample (r d m : ℕ) := Fin m → Direction d × Direction r

/-- For positive dimension, normalized angular measure from Euclidean volume. -/
def spherical (q : ℕ) : Measure (Direction q) :=
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin q))).toSphere
  (μ Set.univ)⁻¹ • μ

/-- Independent uniform keys and values, independently repeated at each time. -/
def sampleLaw (r d m : ℕ) : Measure (Sample r d m) :=
  Measure.pi fun _ : Fin m => (spherical d).prod (spherical r)

/-- A pair of real gates for each time and each possible history through that time. -/
abbrev Schedule (r d m : ℕ) :=
  (t : Fin m) → (Set.Iic t → Direction d × Direction r) → ℝ × ℝ

/-- Borel functions of the inclusive prefix, hence adapted to its generated σ-field.
The first output is the erase rate in [0,1], forced to zero in write-only mode
(`erase = false`). The second output is an unrestricted real write strength. -/
def Admissible {r d m : ℕ} (erase : Bool) (g : Schedule r d m) : Prop :=
  ∀ t, Measurable (g t) ∧ ∀ h, (g t h).1 ∈ Set.Icc (0 : ℝ) 1 ∧
    (erase = false → (g t h).1 = 0)

/-- Starting at zero, multiply on the right by `I - b k kᵀ` then add `w v kᵀ`
at each time in increasing order. -/
def memory {r d m : ℕ} (g : Schedule r d m) (ω : Sample r d m) :
    Matrix (Fin r) (Fin d) ℝ :=
  (List.finRange m).foldl (fun S t =>
    let k : Fin d → ℝ := (ω t).1.val
    let v : Fin r → ℝ := (ω t).2.val
    let a := g t (fun i => ω i.val)
    S * (1 - a.1 • vecMulVec k k) + a.2 • vecMulVec v k) 0

/-- At each stored key the matching value must strictly beat every rival
by inner product with the final readout. Ties fail. -/
def Perfect {r d m : ℕ} (g : Schedule r d m) (ω : Sample r d m) : Prop :=
  ∀ i j : Fin m, i ≠ j →
    let y := (memory g ω).mulVec (ω i).1.val
    dotProduct (ω j).2.val y < dotProduct (ω i).2.val y

/-- Probability of simultaneous strict recall under the product law. -/
def recallProb {r d m : ℕ} (g : Schedule r d m) : ℝ :=
  (sampleLaw r d m).real {ω | Perfect g ω}

/-- Supremum over the allowed schedules for this triple of dimensions and length. -/
def supRecall (erase : Bool) (r d m : ℕ) : ℝ :=
  sSup {p : ℝ | ∃ g : Schedule r d m, Admissible erase g ∧ p = recallProb g}

/-- Initial lengths for which every load from two onward admits an actual
schedule with success probability at least one half. -/
def feasible (erase : Bool) (r d : ℕ) : Set ℕ :=
  {k | ∀ m : ℕ, 2 ≤ m → m ≤ k →
    ∃ g : Schedule r d m, Admissible erase g ∧ 1 / 2 ≤ recallProb g}

/-- The largest such length when bounded. The set always contains one.
The capacity bounds include eventual existence of the maximum. -/
def capacity (erase : Bool) (r d : ℕ) : ℕ := sSup (feasible erase r d)

/-- Write-only threshold. All logarithms here are natural. -/
def M_write (r d : ℕ) : ℝ :=
  (r : ℝ) * d / (2 * Real.log ((r : ℝ) * d) + Real.log r)

/-- Upper threshold for all causal schedules. -/
def M_up (r d : ℕ) : ℝ :=
  (r : ℝ) * d / (2 * Real.log ((r : ℝ) * d) + Real.log (min r d : ℕ))

/-- Achievable scale with erasing, including the larger logarithmic penalty
`log (r/d)` when `r > d²`. -/
def M_low (r d : ℕ) : ℝ :=
  (r : ℝ) * d / (2 * Real.log ((r : ℝ) * d) +
    if r ≤ d then Real.log r else max (Real.log d) (Real.log ((r : ℝ) / d)))

/-- The conjectured scale tested in Theorem 7 of the paper. -/
def M_causal (r d : ℕ) : ℝ :=
  (Real.log 2 / 4) * ((r : ℝ) * d) / Real.log ((r : ℝ) * d)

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

/-- The explicit gain curve increases from one to eight sevenths
on the interval from the linear to the quadratic boundary. -/
theorem gain_curve :
    StrictMonoOn (fun x : ℝ => (3 * x + 2) / (2 * x + 3)) (Set.Icc 1 2) ∧
    (∀ x ∈ Set.Ioc (1 : ℝ) 2, 1 < (3 * x + 2) / (2 * x + 3) ∧
      (3 * x + 2) / (2 * x + 3) ≤ 8 / 7) ∧
    (3 * (2 : ℝ) + 2) / (2 * 2 + 3) = 8 / 7 := by
  sorry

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
  sorry

end CausalEraseGatesRaiseLinearAttentionRecall
