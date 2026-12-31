/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Probability
public import Mathlib.Tactic.Linarith

/-!
# Final score margins for the two proof directions
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
variable {r d m : ℕ}

/-- Main diagonal after a possible upward correction in the first epoch.
The last error absorbs the subsequent epochs. -/
theorem diagonal_repair {x y t : ℝ} (ht : 0 < t) (hx : -1.5 ≤ x)
    (hy : 1 + x + (if x ≤ -t then 2 else 0) - t ≤ y) : 1 - 2*t ≤ y := by
  split at hy <;> linarith

/-- The same downward correction is used for main competitors and
competitors written before the last epoch. -/
theorem rival_repair {x y t : ℝ} (ht : t ≤ 1/10) (hx : x ≤ 1.5)
    (hy : y ≤ x - (if 1 - 10*t ≤ x then 2 else 0) + t) : y ≤ 1 - 9*t := by
  split at hy <;> linarith

/-- The constant here is a sufficient bound for the combined error in a
late item's two scores, including changes after its insertion. -/
theorem fresh_margin {w e y z : ℝ} (hw : 4 ≤ w) (he : e ≤ 1/10)
    (h : w - 3 - e*(1+w) ≤ y - z) : z < y := by
  linarith [mul_le_mul_of_nonneg_right he (show 0 ≤ 1+w by linarith)]

/-- Section 3.8, after aggregating the epoch errors and excluding last-epoch
rivals above the threshold. The two alternatives concern the queried key. -/
theorem perfect_of_margins (g : Schedule r d m) (ω : Sample r d m) (main : Set (Fin m))
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10)
    (diag : ∀ i ∈ main, ∃ x : ℝ, -1.5 ≤ x ∧
      1 + x + (if x ≤ -t then 2 else 0) - t ≤
        dotProduct (ω i).2.val ((memory g ω).mulVec (ω i).1.val))
    (rival : ∀ i ∈ main, ∀ j, i ≠ j → ∃ x : ℝ, x ≤ 1.5 ∧
      dotProduct (ω j).2.val ((memory g ω).mulVec (ω i).1.val) ≤
        x - (if 1 - 10*t ≤ x then 2 else 0) + t)
    (fresh : ∀ i ∉ main, ∀ j, i ≠ j → ∃ w e : ℝ, 4 ≤ w ∧ e ≤ 1/10 ∧
      w - 3 - e*(1+w) ≤ dotProduct (ω i).2.val ((memory g ω).mulVec (ω i).1.val) -
        dotProduct (ω j).2.val ((memory g ω).mulVec (ω i).1.val)) : Perfect g ω := by
  intro i j hij
  by_cases hi : i ∈ main
  · obtain ⟨_,hx,hy⟩ := diag i hi
    obtain ⟨_,hz,hw⟩ := rival i hi j hij
    exact lt_of_le_of_lt (rival_repair ht' hz hw)
      (lt_of_lt_of_le (by linarith) (diagonal_repair ht hx hy))
  · obtain ⟨_,_,hw,he,h⟩ := fresh i hi j hij
    exact fresh_margin hw he h

/-- Section 4.3 combines the two exceptional events without assuming their
independence. The relation R can include the old-item restrictions, the
late window and the nonnegative key inner product. -/
theorem window_obstruction (hr : 2 ≤ r) (hd : 2 ≤ d) (g : Schedule r d m)
    (A B : Set (Sample r d m)) (F gap : Sample r d m → ℝ)
    (R : Sample r d m → Fin m → Fin m → Prop)
    (S : Sample r d m → Matrix (Fin r) (Fin d) ℝ)
    (crossing : ∀ ω ∉ A, 0 < F ω → ∃ i j, i ≠ j ∧ R ω i j ∧
      gap ω ≤ dotProduct (ω j).2.val ((S ω).mulVec (ω i).1.val) -
        dotProduct (ω i).2.val ((S ω).mulVec (ω i).1.val))
    (persistence : ∀ ω ∉ B, Perfect g ω → 0 < F ω ∧
      ∀ i j, i ≠ j → R ω i j →
        dotProduct (ω j).2.val ((S ω).mulVec (ω i).1.val) -
        dotProduct (ω i).2.val ((S ω).mulVec (ω i).1.val) - gap ω ≤
        dotProduct (ω j).2.val ((memory g ω).mulVec (ω i).1.val) -
        dotProduct (ω i).2.val ((memory g ω).mulVec (ω i).1.val)) :
    recallProb g ≤ (sampleLaw r d m).real A + (sampleLaw r d m).real B := by
  let _ : NeZero r := ⟨by omega⟩
  let _ : NeZero d := ⟨by omega⟩
  let _ := sampleLaw_probability r d m
  refine le_trans (measureReal_mono ?_) (measureReal_union_le A B)
  intro ω hω
  by_contra hn
  obtain ⟨ha,hb⟩ := not_or.mp hn
  obtain ⟨hf,h⟩ := persistence ω hb hω
  obtain ⟨i,j,hij,hr',hgap⟩ := crossing ω ha hf
  exact (sub_neg.mpr ((show Perfect g ω from hω) i j hij)).not_ge
    ((sub_nonneg.mpr hgap).trans (h i j hij hr'))

end CausalEraseGatesRaiseLinearAttentionRecall
