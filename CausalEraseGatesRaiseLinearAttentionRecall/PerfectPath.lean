/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.ScorePath

/-!
# Strict recall from the epoch score trajectory
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix

/-- Section 3.8. Epoch zero is the main block. Later pairs are tested
on arrival of the second item, with one additional repair opportunity
for a main query unless its rival arrives in the last batch. -/
theorem perfect_path {r d m E : ℕ} (g : Schedule r d m) (x : Sample r d m)
    (a : Fin m → ℕ) (w : Fin m → ℝ) (D : ℕ → Fin m → Fin m → ℝ)
    {z t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/20) (hz : 0 ≤ z) (he : ((E:ℝ)+2)*z ≤ t)
    (hE : 0 < E) (ha : ∀ i, a i ≤ E) (hw : ∀ i, 0 < a i → 4 ≤ w i)
    (hD : ∀ i j, D E i j = (x j).2.val ⬝ᵥ ((memory g x) *ᵥ (x i).1.val))
    (diag : ∀ i, a i = 0 → ∃ y : ℝ, -1.5 ≤ y ∧ 1+y-z ≤ D 0 i i ∧
      D 0 i i + (if y ≤ -t then 2 else 0) - z ≤ D 1 i i ∧
      ∀ e, 1 ≤ e → e < E → D e i i - z ≤ D (e+1) i i)
    (main : ∀ i j, a i = 0 → a j = 0 → i ≠ j →
      ∃ y : ℝ, y ≤ 1.5 ∧ D 0 i j ≤ y+z ∧
        D 1 i j ≤ D 0 i j - (if 1-10*t ≤ y then 2 else 0) + z ∧
        ∀ e, 1 ≤ e → e < E → D (e+1) i j ≤ D e i j + z)
    (late : ∀ i j n, a i = 0 → a j = n+1 →
      D n i j ≤ 1.5 ∧ D (n+1) i j ≤ D n i j + z ∧
      (n+1 < E → D (n+2) i j ≤ D (n+1) i j -
        (if 1-10*t ≤ D n i j then 2 else 0) + z) ∧
      (n+1 = E → D n i j < 1-10*t) ∧
      ∀ e, n+2 ≤ e → e < E → D (e+1) i j ≤ D e i j + z)
    (own : ∀ i, 0 < a i → w i - 1.5 - z*(1+w i) ≤ D (a i) i i ∧
      ∀ e, a i ≤ e → e < E → D e i i - z*(1+w i) ≤ D (e+1) i i)
    (rival : ∀ i j, 0 < a i → i ≠ j →
      D (max (a i) (a j)) i j ≤ 1.5 + z*(1+w i) ∧
      ∀ e, max (a i) (a j) ≤ e → e < E → D (e+1) i j ≤ D e i j + z*(1+w i)) :
    Perfect g x := by
  apply perfect_of_margins g x {i | a i = 0} ht (by linarith)
  · intro i hi
    obtain ⟨y,hy,h₀,h₁,hs⟩ := diag i hi
    refine ⟨y,hy,?_⟩
    rw [← hD]
    exact main_own_path (fun e => D e i i) hE hz he h₀ h₁ hs
  · intro i hi j hij
    simp only [← hD]
    cases hj : a j with
    | zero =>
      obtain ⟨y,hy,h₀,h₁,hs⟩ := main i j hi hj hij
      exact ⟨y,hy,main_rival_path (fun e => D e i j) hE hz he h₀ h₁ hs⟩
    | succ n =>
      obtain ⟨hf,hin,hn,hl,hs⟩ := late i j n hi hj
      exact later_rival_path (fun e => D e i j) (a := n) (hj.ge.trans (ha j)) hz he hf hin hn hl hs
  · intro i hi j hij
    have h : 0 < a i := Nat.pos_of_ne_zero hi
    obtain ⟨h₀,hs⟩ := own i h
    obtain ⟨hg,hr⟩ := rival i j h hij
    refine ⟨w i,1/10,hw i h,le_rfl,?_⟩
    rw [← hD,← hD]
    exact fresh_gap_path (fun e => D e i i) (fun e => D e i j) (hw i h)
      (ha i) (max_le (ha i) (ha j)) hz (he.trans ht') h₀ hg hs hr
end CausalEraseGatesRaiseLinearAttentionRecall
