/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.FlatEvent

/-!
# Testing diagonal scores on a selected subset of the old items
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


variable {m : ℕ} {T B : ℝ} {β : Fin m → ℝ}

theorem flat_subset (hT : 0 ≤ T) (h : ∀ a : FlatCoefficients m T, ∑ i, a.val i * β i ≤ B)
    (s : Finset (Fin m)) (u : Fin m → ℝ) {L : ℝ} (hL : 0 < L)
    (hs : ∑ i ∈ s, (u i)^2 ≤ L^2) (hu : ∀ i ∈ s, |u i| ≤ T/√m*L) :
    ∑ i ∈ s, u i * β i ≤ B*L := by
  let a (i : Fin m) := if i ∈ s then u i/L else 0
  have ha : ∑ i, (a i)^2 ≤ 1 := by
    rw [← Finset.sum_subset (Finset.subset_univ s) (f := fun i => (a i)^2)
      (by intro i _ hi; simp [a,hi])]
    calc
      _ = (∑ i ∈ s, (u i)^2)/L^2 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i hi => by simp [a,hi,div_pow]
      _ ≤ 1 := (div_le_one (by positivity)).mpr hs
  have hb (i) : |a i| ≤ T/√m := by
    by_cases hi : i ∈ s
    · simp only [a,hi,↓reduceIte,abs_div,abs_of_pos hL]
      exact (div_le_iff₀ hL).mpr (hu i hi)
    · simp only [a,hi,↓reduceIte,abs_zero]
      positivity
  have hx : ∑ i, a i * β i ≤ B := h ⟨a,ha,hb⟩
  rw [← Finset.sum_subset (Finset.subset_univ s) (f := fun i => a i * β i)
    (by intro i _ hi; simp [a,hi])] at hx
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hx hL.le)
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi => by rw [show a i = u i/L by simp [a,hi]]; field_simp

theorem diagonal_energy (hT : 0 ≤ T)
    (h : ∀ a : FlatCoefficients m T, ∑ i, a.val i * β i ≤ B)
    (s : Finset (Fin m)) {L : ℝ} (hL : 0 < L)
    (hs : ∀ i ∈ s, |β i| ≤ T/√m*L) :
    √(∑ i ∈ s, (β i)^2) ≤ max L B := by
  let ρ := √(∑ i ∈ s, (β i)^2)
  by_cases hr : ρ ≤ L
  · exact le_max_of_le_left hr
  have hρ : 0 < ρ := hL.trans (lt_of_not_ge hr)
  have he : ρ^2 = ∑ i ∈ s, (β i)^2 := Real.sq_sqrt (by positivity)
  have hb := flat_subset hT h s β hρ he.ge fun i hi =>
    (hs i hi).trans (mul_le_mul_of_nonneg_left (le_of_not_ge hr) (by positivity))
  simp only [← sq,← he] at hb
  rw [sq] at hb
  exact le_max_of_le_right (le_of_mul_le_mul_right hb hρ)

end CausalEraseGatesRaiseLinearAttentionRecall
