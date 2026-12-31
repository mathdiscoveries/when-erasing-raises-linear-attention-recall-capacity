/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.InitialMembership

/-!
# Incidence counts and distinguished scores for the initial batches
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d m B D : ℕ} (main : Finset (Fin m)) (block : Fin m → Fin B)
    (C τ δ : ℝ)
local notation "J" => (fun a => Finset.filter (fun j => block j = a) main)
local notation "F" => (fun a b => Finset.filter (fun j => block j ∉ (insert a (singleton b : Finset (Fin B)))) main)

variable (x : Sample r d m)
local notation "M" => (fun a b => writesOn (F a b) x)
local notation "K" => (fun i => Subtype.val (Prod.fst (x i)))
local notation "V" => (fun i => Subtype.val (Prod.snd (x i)))
local notation "W" => (fun a b i => Matrix.toEuclideanLin (M a b) (K i))
local notation "S" => (fun i j => V j ⬝ᵥ (M (block i) (block j) *ᵥ K i))
local notation "L" => (fun a b (i : J b) => dangerList D (Finset.erase (J a) (Subtype.val i))
    (W a b) C τ (Prod.snd (x (Subtype.val i))))
local notation "O" => (fun a (i : J a) => dangerList D (singleton (Subtype.val i))
    (fun p => -W a a p) C δ (Prod.snd (x (Subtype.val i))))


theorem initial_rival_count
    (hr : ∀ i ∈ main, ((main.erase i).filter fun j => τ ≤ S i j).card < D)
    (hc : ∀ i ∈ main, ((main.erase i).filter fun j => τ ≤ S j i).card < D)
    (he : ∀ i ∈ main, ∀ j ∈ main, ‖W (block i) (block j) i‖ ^ 2 ≤ C)
    (a b : Fin B) (p : Fin m) (hp : p ∈ main) :
    (Finset.univ.filter fun i => p ∈ L a b i).card ≤ D := by
  apply le_trans _ (hr p hp).le
  apply hit_count _ (L a b)
  intro i hi
  obtain ⟨_,_,hne,hs⟩ := (initial_rival_mem main block C τ x hc he a b i p).mp hi
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨hne.symm,(Finset.mem_filter.mp i.property).1⟩,hs⟩

theorem initial_own_count
    (hD : 1 ≤ D)
    (he : ∀ i ∈ main, ∀ j ∈ main, ‖W (block i) (block j) i‖ ^ 2 ≤ C)
    (a : Fin B) (p : Fin m) :
    (Finset.univ.filter fun i => p ∈ O a i).card ≤ D := by
  refine le_trans (hit_count _ (O a) p {p} ?_) (by simpa using hD)
  intro i hi
  exact Finset.mem_singleton.mpr ((initial_own_mem main block C δ x hD he a i p).mp hi).1.symm

theorem initial_rival_indicator
    (hc : ∀ i ∈ main, ((main.erase i).filter fun j => τ ≤ S j i).card < D)
    (he : ∀ i ∈ main, ∀ j ∈ main, ‖W (block i) (block j) i‖ ^ 2 ≤ C)
    (p l : Fin m) (hp : p ∈ main) (hl : l ∈ main) :
    (∑ a, ∑ b, ∑ i : J b, (if i.val = l then (1:ℝ) else 0) *
      (if p ∈ L a b i then 1 else 0)) = if p ≠ l ∧ τ ≤ S p l then 1 else 0 := by
  have aux (a b : Fin B) :
      (∑ i : J b, (if i.val = l then (1:ℝ) else 0) *
        (if p ∈ L a b i then 1 else 0)) =
        if block p = a ∧ block l = b ∧ p ≠ l ∧ τ ≤ S p l then 1 else 0 := by
    apply hit_indicator (J b) (L a b)
    · intro i hi
      have hb : block l = b := hi ▸ (Finset.mem_filter.mp i.property).2
      rw [initial_rival_mem main block C τ x hc he,hi]
      simp only [hp,hb,true_and]
    exact fun h => Finset.mem_filter.mpr ⟨hl,h.2.1⟩
  simp_rw [aux]
  simp [ite_and]

theorem initial_own_indicator
    (hD : 1 ≤ D)
    (he : ∀ i ∈ main, ∀ j ∈ main, ‖W (block i) (block j) i‖ ^ 2 ≤ C)
    (p l : Fin m) (hl : l ∈ main) :
    (∑ a, ∑ i : J a, (if i.val = l then (1:ℝ) else 0) *
      (if p ∈ O a i then 1 else 0)) = if p = l ∧ S p l ≤ -δ then 1 else 0 := by
  have aux (a : Fin B) :
      (∑ i : J a, (if i.val = l then (1:ℝ) else 0) *
        (if p ∈ O a i then 1 else 0)) =
        if block l = a ∧ p = l ∧ S p l ≤ -δ then 1 else 0 := by
    apply hit_indicator (J a) (O a)
    · intro i hi
      have ha : block l = a := hi ▸ (Finset.mem_filter.mp i.property).2
      rw [initial_own_mem main block C δ x hD he,hi]
      simp only [ha,true_and]
    exact fun h => Finset.mem_filter.mpr ⟨hl,h.1⟩
  simp_rw [aux]
  simp [ite_and]

end CausalEraseGatesRaiseLinearAttentionRecall
