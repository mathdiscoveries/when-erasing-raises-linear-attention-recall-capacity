/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.WritesOn
public import CausalEraseGatesRaiseLinearAttentionRecall.LatePair

/-!
# Score envelope for pair-dependent deletions
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
variable {m r d : ℕ}

/-- Allow the pair test to impose its own membership restrictions. -/
theorem all_pairs {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (s : Finset (Fin m)) (P : Ω → Fin m → Fin m → Prop) {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ i ∈ s, ∀ j ∈ s, μ.real {x | ¬ P x i j} ≤ p) :
    μ.real {x | ¬ ∀ i ∈ s, ∀ j ∈ s, P x i j} ≤ (m:ℝ) * (m * p) := by
  have hc : (s.card:ℝ) ≤ m := by exact_mod_cast (Finset.card_le_univ s).trans (by simp)
  refine (bad_family μ s (fun x i => ∀ j ∈ s, P x i j)
    (fun i hi => bad_family μ s (fun x j => P x i j) (h i hi))).trans ?_
  exact mul_le_mul hc (mul_le_mul_of_nonneg_right hc hp) (by positivity) (by positivity)

/-- The score cutoff with its energy test, including the diagonal. -/
theorem deleted_scores [NeZero r] [NeZero d] (s : Finset (Fin m))
    (I : Fin m → Fin m → Finset (Fin m)) (hi : ∀ i ∈ s, ∀ j ∈ s, i ∉ I i j)
    {A L H τ : ℝ} (ha : 0 < A) (h : 40*L ≤ (d:ℝ)*A^2) (ht : A*√H ≤ τ) :
    (sampleLaw r d m).real {x | ¬ ∀ i ∈ s, ∀ j ∈ s,
      let M := writesOn (I i j) x
      (∑ l, (Mᵀ *ᵥ (x j).2.val) l ^ 2) ≤ H →
        |(x j).2.val ⬝ᵥ (M *ᵥ (x i).1.val)| ≤ τ} ≤
      (m:ℝ) * (m * (2 * exp (-(20*L)))) := by
  let _ := sampleLaw_probability r d m
  apply all_pairs _ _ _ (by positivity)
  intro i hi' j hj
  refine (measureReal_mono ?_).trans (late_score j i (writes_entry (I i j))
    (writes_fixed (hi i hi' j hj)) ha h)
  intro x hx
  simp only [Set.mem_ofPred_eq,not_imp,not_le] at hx
  exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_left (sqrt_le_sqrt hx.1) ha.le).trans ht) hx.2

end CausalEraseGatesRaiseLinearAttentionRecall
