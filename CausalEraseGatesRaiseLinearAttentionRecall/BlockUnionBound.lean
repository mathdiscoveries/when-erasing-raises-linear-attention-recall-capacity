/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.ListUnion

/-!
# Counting the family of block deletions
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
variable {B : ℕ}

/-- Group deletion tests by the exact number of removed blocks. -/
theorem block_union_bound {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (D : ℕ) (P : Ω → Finset (Fin B) → Prop) {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ A : Finset (Fin B), A.card ≤ D → μ.real {x | ¬ P x A} ≤ p) :
    μ.real {x | ¬ ∀ A : Finset (Fin B), A.card ≤ D → P x A} ≤
      ((D:ℝ)+1) * (((B:ℝ)+1)^D * p) := by
  let Q := fun x n => ∀ A ∈ (Finset.univ : Finset (Fin B)).powersetCard n, P x A
  have hn (n) (he : n ∈ Finset.range (D+1)) :
      μ.real {x | ¬ Q x n} ≤ ((B:ℝ)+1)^D * p := by
    have he' := Nat.le_of_lt_succ (Finset.mem_range.mp he)
    have hc := bad_family μ (Finset.univ.powersetCard n) P (a := p)
      (fun A hA => h A ((Finset.mem_powersetCard.mp hA).2.le.trans he'))
    refine hc.trans (mul_le_mul_of_nonneg_right ?_ hp)
    rw [Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
    have hk : B.choose n ≤ (B+1)^D := (Nat.choose_le_pow B n).trans
      ((Nat.pow_le_pow_left (Nat.le_succ B) n).trans (Nat.pow_le_pow_right (by omega) he'))
    exact_mod_cast hk
  have hb := bad_family μ _ Q hn
  rw [Finset.card_range,Nat.cast_add,Nat.cast_one] at hb
  refine (measureReal_mono ?_).trans hb
  intro x hx hh
  apply hx
  intro A ha
  exact hh A.card (Finset.mem_range.mpr (Nat.lt_succ_of_le ha)) A
    (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩)
end CausalEraseGatesRaiseLinearAttentionRecall
