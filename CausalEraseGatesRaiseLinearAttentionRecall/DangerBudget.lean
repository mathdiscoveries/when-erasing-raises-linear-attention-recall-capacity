/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.DangerList

/-!
# Inclusion probability budgets
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
variable {ι : Type} [Fintype ι] {r m : ℕ} [NeZero r]
local notation "V" => EuclideanSpace ℝ (Fin r)

/-- Charge each key only for the rules in which it is eligible. This
keeps the sharper diagonal budget for singleton lists. -/
theorem danger_budget (I : ι → Finset (Fin m)) (w : ι → Fin m → V) (D : ℕ)
    {C τ b : ℝ} (ht : 0 < τ) (hb : 0 ≤ b) (h : 2*C*b ≤ r*τ^2) (j : Fin m) :
    (∑ i, (spherical r).real {v | j ∈ dangerList D (I i) (w i) C τ v}) ≤
      ((Finset.univ.filter fun i => j ∈ I i).card:ℝ) * exp (-b) := by
  calc
    _ = ∑ i ∈ Finset.univ.filter (fun i => j ∈ I i),
        (spherical r).real {v | j ∈ dangerList D (I i) (w i) C τ v} := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hj => ?_
      have he (v) : j ∉ dangerList D (I i) (w i) C τ v :=
        fun hv => hj (Finset.mem_filter.mpr ⟨hi,(danger_mem hv).1⟩)
      simp [he]
    _ ≤ _ := by
      have hl := Finset.sum_le_sum (s := Finset.univ.filter fun i => j ∈ I i)
        (fun i _ => danger_probability (I i) (w i) D j ht hb h)
      simpa using hl

theorem danger_total (I : ι → Finset (Fin m)) (w : ι → Fin m → V) (D : ℕ)
    {C τ b q : ℝ} (ht : 0 < τ) (hb : 0 ≤ b) (h : 2*C*b ≤ r*τ^2)
    (hq : ∀ j, ((Finset.univ.filter fun i => j ∈ I i).card:ℝ) * exp (-b) ≤ q) :
    (∑ i, ∑ j, (spherical r).real {v | j ∈ dangerList D (I i) (w i) C τ v}) ≤ m*q := by
  rw [Finset.sum_comm]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    (danger_budget I w D ht hb h j).trans (hq j))

end CausalEraseGatesRaiseLinearAttentionRecall
