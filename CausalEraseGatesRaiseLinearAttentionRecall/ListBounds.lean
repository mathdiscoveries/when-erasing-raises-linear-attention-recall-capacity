/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.ListUnion
public import CausalEraseGatesRaiseLinearAttentionRecall.ListCap

/-!
# Joint probability bound for the two orientations of the danger lists
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
variable {m r d : ℕ}

/-- The witnesses for the row and column tests can use different energy ceilings. -/
theorem list_caps [NeZero r] [NeZero d]
    (I : Fin m → Finset (Fin m) → Finset (Fin m)) (D : ℕ)
    (hI : ∀ i J, Disjoint (I i J) J)
    {a b C H : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hc : 2*C*b ≤ (r:ℝ)*a^2) (hh : 2*H*b ≤ (d:ℝ)*a^2) :
    (sampleLaw r d m).real {x | ∃ i J, i ∉ J ∧ J.card = D ∧
      (((∑ l, (writesOn (I i J) x *ᵥ (x i).1.val) l ^ 2) ≤ C ∧
        ∀ j ∈ J, a ≤ (x j).2.val ⬝ᵥ (writesOn (I i J) x *ᵥ (x i).1.val)) ∨
       ((∑ l, ((writesOn (I i J) x)ᵀ *ᵥ (x i).2.val) l ^ 2) ≤ H ∧
        ∀ j ∈ J, a ≤ (x i).2.val ⬝ᵥ (writesOn (I i J) x *ᵥ (x j).1.val)))} ≤
      (m:ℝ) * ((m:ℝ)^D * (exp (-b)^D + exp (-b)^D)) := by
  let _ := sampleLaw_probability r d m
  apply list_union _ _ (by positivity)
  intro i J hi hJ
  rw [Set.ofPred_or, ← hJ]
  exact (measureReal_union_le _ _).trans (add_le_add
    (row_cap _ _ _ hi (hI i J) ha hb hc) (column_cap _ _ _ hi (hI i J) ha hb hh))

/-- Extract a forbidden sublist even when many neighbours share a block. -/
theorem few_large (main : Finset (Fin m)) (D : ℕ)
    (R : Fin m → Fin m → Prop) [∀ i, DecidablePred (R i)]
    (h : ∀ i ∈ main, ∀ J ⊆ main, i ∉ J → J.card = D → (∀ j ∈ J, R i j) → False) :
    ∀ i ∈ main, ((main.erase i).filter (R i)).card < D := by
  intro i hi
  by_contra! he
  obtain ⟨J,hJ,hD⟩ := Finset.exists_subset_card_eq he
  have hk (j) (hj : j ∈ J) := Finset.mem_filter.mp (hJ hj)
  exact h i hi J (fun j hj => (Finset.mem_erase.mp (hk j hj).1).2)
    (fun e => Finset.notMem_erase i _ (hk i e).1) hD (fun j hj => (hk j hj).2)

end CausalEraseGatesRaiseLinearAttentionRecall
