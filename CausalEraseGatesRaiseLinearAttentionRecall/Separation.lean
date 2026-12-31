/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Ratios

/-!
# Separation and cluster points from the half-probability capacity bounds
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


theorem separation {r d : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    (dims : ∀ᶠ n in atTop, 2 ≤ r n ∧ 2 ≤ d n)
    (w : Tendsto (fun n => (capacity false (r n) (d n) : ℝ) / M_write (r n) (d n))
      atTop (𝓝 1))
    (c : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      (1 - δ) * M_low (r n) (d n) ≤ (capacity true (r n) (d n) : ℝ) ∧
      (capacity true (r n) (d n) : ℝ) ≤ (1 + δ) * M_up (r n) (d n))
    {ρ : ℝ} (hp : 0 < ρ)
    (h : Tendsto (fun n => log (r n) / log (d n)) atTop (𝓝 ρ)) :
    let f := fun n => (capacity true (r n) (d n) : ℝ) / capacity false (r n) (d n)
    ((ρ ≤ 1 → Tendsto f atTop (𝓝 1)) ∧
      (1 < ρ ∧ ρ ≤ 2 → Tendsto f atTop (𝓝 ((3 * ρ + 2) / (2 * ρ + 3)))) ∧
      (2 < ρ → ∀ L : ℝ, MapClusterPt L atTop f →
        (3 * ρ + 2) / (3 * ρ + 1) ≤ L ∧ L ≤ (3 * ρ + 2) / (2 * ρ + 3))) ∧
    ((∃ k : ℝ, 1 < k ∧ ∀ᶠ n in atTop, k ≤ f n) ↔ 1 < ρ) ∧
      (2 < ρ → 1 < (3 * ρ + 2) / (3 * ρ + 1)) := by
  intro f
  have H := ratio_bounds hd dims w c hp h
  have lo : ρ ≤ 1 → Tendsto f atTop (𝓝 1) := by
    intro hρ
    dsimp only at H
    rw [min_eq_left hρ, max_eq_left (by linarith), show 2*(ρ+1)+ρ = 3*ρ+2 by ring,
        div_self (by positivity)] at H
    exact tendsto_order.mpr H
  have hi : 1 < ρ → 1 < (3*ρ+2) / (2*(ρ+1) + max (min ρ 1) (ρ-1)) := by
    intro hρ
    rw [min_eq_right hρ.le, one_lt_div (by positivity)]
    rcases le_total 1 (ρ-1) with ht | ht
    · rw [max_eq_right ht]; linarith
    · rw [max_eq_left ht]; linarith
  refine ⟨⟨lo, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨hρ,hρ'⟩
    dsimp only at H
    rw [min_eq_right hρ.le, max_eq_left (by linarith), show 2*(ρ+1)+1 = 2*ρ+3 by ring] at H
    exact tendsto_order.mpr H
  · intro hρ L hL
    dsimp only at H
    rw [min_eq_right (by linarith), max_eq_right (by linarith),
      show 2*(ρ+1)+(ρ-1) = 3*ρ+1 by ring, show 2*(ρ+1)+1 = 2*ρ+3 by ring] at H
    exact bound_cluster H hL
  · rintro ⟨k,hk,hk'⟩
    by_contra! hρ
    exact hk.not_ge (ge_of_tendsto (lo hρ) hk')
  · intro hρ
    obtain ⟨x,hx,hx'⟩ := exists_between (hi hρ)
    exact ⟨x,hx,(H.1 x hx').mono fun _ h' => h'.le⟩
  · intro _
    rw [one_lt_div (by positivity)]
    linarith

end CausalEraseGatesRaiseLinearAttentionRecall
