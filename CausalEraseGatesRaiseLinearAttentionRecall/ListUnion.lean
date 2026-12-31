/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.LatePair
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# Counting incidence tests in a finite sample
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
variable {m : ℕ}

/-- Enumerate a centre and D distinct neighbours without counting their permutations. -/
theorem list_union {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (P : Ω → Fin m → Finset (Fin m) → Prop) {D : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ i J, i ∉ J → J.card = D → μ.real {x | P x i J} ≤ p) :
    μ.real {x | ∃ i J, i ∉ J ∧ J.card = D ∧ P x i J} ≤
      (m:ℝ) * ((m:ℝ)^D * p) := by
  let R (x : Ω) (i : Fin m) := ∀ J ∈ (Finset.univ.erase i).powersetCard D, ¬ P x i J
  have hi (i : Fin m) (_ : i ∈ Finset.univ) : μ.real {x | ¬ R x i} ≤ (m:ℝ)^D * p := by
    have hb := bad_family μ ((Finset.univ.erase i).powersetCard D) (fun x J => ¬ P x i J)
      (a := p) (by
        intro J hj
        obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hj
        simpa only [not_not] using h i J (fun e => Finset.notMem_erase i _ (hs e)) hc)
    refine hb.trans (mul_le_mul_of_nonneg_right ?_ hp)
    rw [Finset.card_powersetCard]
    exact_mod_cast (Nat.choose_le_pow _ D).trans (Nat.pow_le_pow_left
      (Finset.card_le_univ _ |>.trans (by simp : (Fintype.card (Fin m)) ≤ m)) D)
  have hb := bad_family μ Finset.univ R hi
  rw [Finset.card_univ,Fintype.card_fin] at hb
  refine (measureReal_mono ?_).trans hb
  rintro x ⟨i,J,hi',hc,hj⟩ he
  refine he i (Finset.mem_univ i) J (Finset.mem_powersetCard.mpr ⟨?_,hc⟩) hj
  intro k hk
  exact Finset.mem_erase.mpr ⟨by rintro rfl; contradiction,Finset.mem_univ _⟩
end CausalEraseGatesRaiseLinearAttentionRecall
