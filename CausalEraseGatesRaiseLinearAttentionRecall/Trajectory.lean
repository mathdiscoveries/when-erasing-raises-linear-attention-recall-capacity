/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.PerfectPath

/-!
# Passing from the signed repair recursion to recall
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix

set_option maxHeartbeats 800000 in
/-- Sections 3.5 and 3.8. The innovation in the score recursion includes
the self write only. Off-diagonal write overlap is included in the
weight-dependent tolerance. The final hypothesis treats uncorrected rivals. -/
theorem trajectory_recall {r d m E : ℕ} (g : Schedule r d m) (x : Sample r d m)
    (a : Fin m → ℕ) (w : Fin m → ℝ) (D : ℕ → Fin m → Fin m → ℝ)
    (Y : Fin m → Fin m → ℝ)
    {z t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/20) (hz : 0 ≤ z) (he : ((E:ℝ)+2)*(2*z) ≤ t)
    (hE : 0 < E) (ha : ∀ i, a i ≤ E) (hw : ∀ i, 0 < a i → 4 ≤ w i)
    (hD : ∀ i j, D E i j = (x j).2.val ⬝ᵥ ((memory g x) *ᵥ (x i).1.val))
    (hY : ∀ i j, a i = 0 → a j = 0 → |Y i j| ≤ 1.5 ∧
      |D 0 i j - ((if i = j then 1 else 0) + Y i j)| ≤ z)
    (hf : ∀ n, n < E → ∀ i j, max (a i) (a j) = n+1 →
      |D n i j| ≤ 1.5 + (if 0 < a i ∧ a i ≤ n then z*w i else 0))
    (hs : ∀ n, n < E → ∀ i j, a i ≤ n+1 → a j ≤ n+1 →
      let ρ : ℝ := if n = 0 then
        (if a i = 0 ∧ a j = 0 then
          (if i ≠ j ∧ 1-10*t ≤ Y i j then 2 else 0) -
          (if i = j ∧ Y i j ≤ -t then 2 else 0) else 0)
        else if a i = 0 ∧ a j = n ∧ 1-10*t ≤ D (n-1) i j then 2 else 0
      |D (n+1) i j - (D n i j - ρ + (if a i = n+1 ∧ i = j then w i else 0))| ≤
        z * (1 + if 0 < a i then w i else 0))
    (hl : ∀ i j, a i = 0 → a j = E → D (E-1) i j < 1-10*t) :
    Perfect g x := by
  have hm (n) (hn : 0 < n) (hn' : n < E) (i j) (hi : a i = 0) (hj : a j < n) :
      |D (n+1) i j - D n i j| ≤ z := by
    have h := hs n hn' i j (by omega) (by omega)
    simpa [hn.ne',hi,hj.ne] using h
  have hn (n) (hn : n < E) (i j) (hi : 0 < a i) (hia : a i ≤ n+1) (hja : a j ≤ n+1) :
      |D (n+1) i j - (D n i j + (if a i = n+1 ∧ i = j then w i else 0))| ≤
        z*(1+w i) := by
    simpa [hi,hi.ne'] using hs n hn i j hia hja
  apply perfect_path g x a w D ht ht' (by positivity) he hE ha hw hD
  · intro i hi
    obtain ⟨hy,h₀⟩ := hY i i hi hi
    have h₁ := hs 0 hE i i (by omega) (by omega)
    simp [hi] at h₀ h₁
    refine ⟨Y i i,(abs_le.mp hy).1,?_,?_,?_⟩
    · linarith [(abs_le.mp h₀).1]
    · linarith [(abs_le.mp h₁).1]
    · intro e he₀ he₁
      linarith [(abs_le.mp (hm e he₀ he₁ i i hi (by omega))).1]
  · intro i j hi hj hij
    obtain ⟨hy,h₀⟩ := hY i j hi hj
    have h₁ := hs 0 hE i j (by omega) (by omega)
    simp [hi,hj,hij] at h₀ h₁
    refine ⟨Y i j,(abs_le.mp hy).2,?_,?_,?_⟩
    · linarith [(abs_le.mp h₀).2]
    · simp only [sub_le_iff_le_add]
      linarith [(abs_le.mp h₁).2]
    · intro e he₀ he₁
      linarith [(abs_le.mp (hm e he₀ he₁ i j hi (by omega))).2]
  · intro i j n hi hj
    have ht₀ : n < E := hj.ge.trans (ha j)
    have h := hf n ht₀ i j (by omega)
    have h' := hs n ht₀ i j (by omega) hj.le
    simp [hi,hj] at h h'
    refine ⟨(abs_le.mp h).2,?_,?_,?_,?_⟩
    · linarith [(abs_le.mp h').2]
    · intro hlt
      have hh := hs (n+1) hlt i j (by omega) (by omega)
      simp [hi,hj] at hh
      simp only [sub_le_iff_le_add]
      linarith [(abs_le.mp hh).2]
    · intro heq
      simpa [← heq] using hl i j hi (hj.trans heq)
    · intro e he₀ he₁
      linarith [(abs_le.mp (hm e (by omega) he₁ i j hi (by omega))).2]
  · intro i hi
    have hz' := mul_nonneg hz (show 0 ≤ 1+w i by linarith [hw i hi])
    constructor
    · obtain ⟨n,hn'⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
      have ht₀ : n < E := hn'.ge.trans (ha i)
      have h := hf n ht₀ i i (by omega)
      have h' := hn n ht₀ i i hi hn'.le hn'.le
      simp [hn'] at h h'
      rw [hn']
      linarith [(abs_le.mp h).1,(abs_le.mp h').1]
    · intro e he₀ he₁
      have h' := hn e he₁ i i hi (by omega) (by omega)
      simp [show a i ≠ e+1 by omega] at h'
      linarith [(abs_le.mp h').1]
  · intro i j hi hij
    have hw' := mul_nonneg hz (show 0 ≤ w i by linarith [hw i hi])
    constructor
    · obtain ⟨n,hn'⟩ := Nat.exists_eq_succ_of_ne_zero
        (show max (a i) (a j) ≠ 0 by omega)
      have ht₀ : n < E := hn'.ge.trans (max_le (ha i) (ha j))
      have h := (abs_le.mp (hf n ht₀ i j hn')).2
      have h' := hn n ht₀ i j hi (by omega) (by omega)
      simp [hij] at h'
      rw [hn']
      split at h <;> linarith [(abs_le.mp h').2]
    · intro e he₀ he₁
      have h' := hn e he₁ i j hi (by omega) (by omega)
      simp [hij] at h'
      linarith [(abs_le.mp h').2]
end CausalEraseGatesRaiseLinearAttentionRecall
