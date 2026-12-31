/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.InitialCorrection
public import CausalEraseGatesRaiseLinearAttentionRecall.HitIndicator
public import CausalEraseGatesRaiseLinearAttentionRecall.ListCap

/-!
# Initial threshold lists on the short-list event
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


theorem initial_rival_mem
    (hc : ∀ i ∈ main, ((main.erase i).filter fun j => τ ≤ S j i).card < D)
    (he : ∀ i ∈ main, ∀ j ∈ main, ‖W (block i) (block j) i‖ ^ 2 ≤ C)
    (a b : Fin B) (i : J b) (p : Fin m) :
    p ∈ L a b i ↔ p ∈ main ∧ block p = a ∧ p ≠ i.val ∧ τ ≤ S p i.val := by
  obtain ⟨hi,hb⟩ := Finset.mem_filter.mp i.property
  have hh (j) (hj : j ∈ (J a).erase i.val) :
      j ∈ main ∧ block j = a ∧ j ≠ i.val := by
    simp only [Finset.mem_erase,Finset.mem_filter] at hj
    exact ⟨hj.2.1,hj.2.2,hj.1⟩
  have hs (j) (ha : block j = a) : S j i.val = ⟪W a b j,V i.val⟫_ℝ := by
    simp only [ha,hb,score_inner]
  have h₁ : (((J a).erase i.val).filter fun j => τ ≤ ⟪W a b j,V i.val⟫_ℝ).card ≤ D := by
    apply le_trans _ (hc i.val hi).le
    apply Finset.card_le_card
    intro j hj
    obtain ⟨hj,hv⟩ := Finset.mem_filter.mp hj
    obtain ⟨hm,ha,hne⟩ := hh j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne,hm⟩,by rw [hs j ha]; exact hv⟩
  have h₂ (j) (hj : j ∈ (J a).erase i.val) : ‖W a b j‖^2 ≤ C := by
    obtain ⟨hm,ha,_⟩ := hh j hj
    have ht := he j hm i.val hi
    simp only [ha,hb] at ht
    exact ht
  dsimp only
  rw [danger_complete h₁ h₂,Finset.mem_filter]
  constructor
  · rintro ⟨hp,ht⟩
    obtain ⟨hm,ha,hne⟩ := hh p hp
    exact ⟨hm,ha,hne,ht.trans_eq (hs p ha).symm⟩
  rintro ⟨hm,ha,hne,ht⟩
  exact ⟨Finset.mem_erase.mpr ⟨hne,Finset.mem_filter.mpr ⟨hm,ha⟩⟩,ht.trans_eq (hs p ha)⟩

theorem initial_own_mem
    (hD : 1 ≤ D)
    (he : ∀ i ∈ main, ∀ j ∈ main, ‖W (block i) (block j) i‖ ^ 2 ≤ C)
    (a : Fin B) (i : J a) (p : Fin m) :
    p ∈ O a i ↔ p = i.val ∧ S p i.val ≤ -δ := by
  obtain ⟨hi,ha⟩ := Finset.mem_filter.mp i.property
  have h₁ : (({i.val} : Finset (Fin m)).filter fun j => δ ≤ ⟪-W a a j,V i.val⟫_ℝ).card ≤ D :=
    (Finset.card_filter_le _ _).trans (by simpa using hD)
  have h₂ (j) (hj : j ∈ ({i.val} : Finset (Fin m))) : ‖-W a a j‖^2 ≤ C := by
    have ht := he i.val hi i.val hi
    simp only [ha] at ht
    rw [Finset.mem_singleton.mp hj,norm_neg]
    exact ht
  dsimp only
  rw [danger_complete h₁ h₂,Finset.mem_filter,Finset.mem_singleton]
  refine and_congr_right fun hp => ?_
  subst p
  simp only [ha,score_inner,inner_neg_left]
  constructor <;> intro h <;> linarith

end CausalEraseGatesRaiseLinearAttentionRecall
