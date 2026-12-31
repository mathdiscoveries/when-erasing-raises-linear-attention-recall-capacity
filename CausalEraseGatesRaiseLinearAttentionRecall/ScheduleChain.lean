/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.BatchLists
public import CausalEraseGatesRaiseLinearAttentionRecall.AdvanceWrite

/-!
# Constructing one schedule from local extensions
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real



open Matrix MeasureTheory
variable {r d m E : ℕ} {erase : Bool} {p l : ℕ → List (Fin m)}
  {a : Fin m → ℕ} (hp : ∀ n i, i ∈ (p n).toFinset ↔ a i ≤ n)
  (hj : ∀ n i, i ∈ (l n).toFinset ↔ a i = n+1)
local notation "X" => Sample r d m
local notation "M" => Matrix (Fin r) (Fin d) ℝ
local notation "S" => (fun (g : Schedule r d m) (n : ℕ) (x : X) => advance g (p n) x 0)
local notation "U" => (fun (g : Schedule r d m) (n : ℕ) (x : X) (i : Fin m) =>
  ite (a i = n+1) (Prod.snd (g i (fun j => x (Subtype.val j)))) 0)
local notation "W" => (fun (g : Schedule r d m) (n : ℕ) (x : X) (i : Fin m) =>
  ite (0 < a i ∧ a i ≤ n) (Prod.snd (g i (fun j => x (Subtype.val j)))) 0)

include hp in
theorem chain_agree (g f : Schedule r d m) {n k : ℕ} (hk : k ≤ n)
    (ha : ∀ i ∈ p n, f i = g i) :
    S f k = S g k := by
  ext x : 1
  exact advance_congr _ _ _ _ _ fun i hi => by
    rw [ha i (List.mem_toFinset.mp ((hp n i).mpr
      (((hp k i).mp (List.mem_toFinset.mpr hi)).trans hk)))]

include hp in
theorem chain_weights (g f : Schedule r d m) {n k : ℕ} (hk : k < n)
    (ha : ∀ i ∈ p n, f i = g i) :
    U f k = U g k := by
  funext x i
  dsimp only
  by_cases hi : a i = k+1
  · rw [ha i (List.mem_toFinset.mp ((hp n i).mpr (by omega)))]
  simp [hi]

include hp in
/-- Local extension suffices for the full schedule. The property sees
only three consecutive prefix states and the current write weights. -/
theorem schedule_chain (hn : (p 0).Nodup)
    (Q : ℕ → (X → M) → (X → M) → (X → M) → (X → Fin m → ℝ) → Prop)
    (hstep : ∀ n, n < E → ∀ g : Schedule r d m, Admissible erase g →
      ∃ f : Schedule r d m, Admissible erase f ∧ (∀ i ∈ p n, f i = g i) ∧
        Q n (S g (n-1)) (S g n) (S f (n+1)) (U f n)) :
    ∃ f : Schedule r d m, Admissible erase f ∧ (∀ x, S f 0 x = writesOn (p 0).toFinset x) ∧
      ∀ n, n < E → Q n (S f (n-1)) (S f n) (S f (n+1)) (U f n) := by
  induction E with
  | zero =>
    obtain ⟨g,hg,hx⟩ := advance_main (r := r) (d := d) (erase := erase) _ hn
    exact ⟨g,hg,hx,fun n hn => by omega⟩
  | succ e ih =>
    obtain ⟨g,hg,hx,hq⟩ := ih fun n hn => hstep n (by omega)
    obtain ⟨f,hf,ha,ht⟩ := hstep e (by omega) g hg
    have hh (k) (hk : k ≤ e) : S f k = S g k := chain_agree hp g f hk ha
    refine ⟨f,hf,?_,?_⟩
    · rw [hh 0 (by omega)]; exact hx
    intro n hne
    rw [hh (n-1) (by omega),hh n (by omega)]
    by_cases he : n = e
    · subst n; exact ht
    rw [hh (n+1) (by omega),chain_weights hp g f (show n < e by omega) ha]
    exact hq n (by omega)

end CausalEraseGatesRaiseLinearAttentionRecall
