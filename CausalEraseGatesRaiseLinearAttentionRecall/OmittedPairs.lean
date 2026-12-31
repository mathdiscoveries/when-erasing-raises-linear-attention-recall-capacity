/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.OmittedRival
public import CausalEraseGatesRaiseLinearAttentionRecall.DeletedScores

/-!
# Uniform off-diagonal errors for a prescribed deletion
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
variable {m r d : ℕ} [NeZero r] [NeZero d] {A L a s : ℝ}

/-- H3 simultaneously on all distinct pairs of omitted items. -/
theorem omitted_pairs (I : Finset (Fin m))
    (hA : 0 < A) (h : 40*L ≤ (d:ℝ)*A^2) (hm : (m:ℝ) ≤ (r:ℝ)*d)
    (ha : 0 < a) (hv : (m:ℝ)*8 ≤ (a/4)^2) (hs : 0 ≤ s) (ht : a*s ≤ m)
    {N : ℝ} (hn : (I.card:ℝ) ≤ N) {R : ℝ} (hR : 0 ≤ R)
    {E : ℝ} (hE : A + R + A * √(s * (N + a*s) / r) ≤ E) :
    (sampleLaw r d m).real {x | ¬ ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      |(x j).2.val ⬝ᵥ (writesOn I x *ᵥ (x i).1.val)| ≤ E} ≤
      (m:ℝ) * (m * ((2 * exp (-(d:ℝ)*A^2/2) + 2 * exp (-(r:ℝ)*R^2/2)) +
      (((m:ℝ)+1) * ((exp (1-s) + m * (2 * (√2 * exp (-(a/16))))) * exp (5/16)) +
      (2 * (√2 * exp (-s/4)) + 2 * exp (-(20*L)))))) := by
  let _ := sampleLaw_probability r d m
  apply all_pairs _ _ _ (by positivity)
  intro i hi j hj
  by_cases he : i = j
  · simp [he]; positivity
  refine (measureReal_mono ?_).trans (omitted_rival hi hj he hA h hm ha hv hs ht hn hR)
  intro x hx
  exact lt_of_le_of_lt hE (lt_of_not_ge fun h => hx fun _ => h)
end CausalEraseGatesRaiseLinearAttentionRecall
