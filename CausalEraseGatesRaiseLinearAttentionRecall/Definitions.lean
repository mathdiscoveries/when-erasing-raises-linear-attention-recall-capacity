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

end CausalEraseGatesRaiseLinearAttentionRecall
