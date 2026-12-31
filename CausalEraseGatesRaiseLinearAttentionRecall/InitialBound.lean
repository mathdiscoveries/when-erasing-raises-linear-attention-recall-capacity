/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.InitialCounts
public import CausalEraseGatesRaiseLinearAttentionRecall.Combine
public import CausalEraseGatesRaiseLinearAttentionRecall.BatchBounds

/-!
# Combining the estimates for the first repair matrix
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
local notation "Y" => (fun a b => repairBatch (J b)
    (fun i => Finset.erase (J a) (Subtype.val i)) C τ (writesOn (F a b)) D x)
local notation "Z" => (fun a => repairBatch (J a)
    (fun i => singleton (Subtype.val i)) C δ (fun z => -writesOn (F a a) z) D x)
local notation "G" => (initialCorrection main block C τ δ D x)
variable {A R H t₁ t₂ t₃ t₄ t₅ : ℝ}

/-- Deterministic part of Lemma 3.3. Each estimated error is charged
once per matrix. Only one block pair can supply a given rival signal. -/
theorem initial_bound
    (hD : 1 ≤ D)
    (hr : ∀ i ∈ main, ((main.erase i).filter fun j => τ ≤ S i j).card < D)
    (hc : ∀ i ∈ main, ((main.erase i).filter fun j => τ ≤ S j i).card < D)
    (he : ∀ i ∈ main, ∀ j ∈ main, ‖W (block i) (block j) i‖ ^ 2 ≤ C)
    (hy : ∀ a b, BatchBounds x main (J b) (L a b) (Y a b) D A R H t₁ t₂ t₃ t₄ t₅)
    (hz : ∀ a, BatchBounds x main (J a) (O a) (Z a) D A R H t₁ t₂ t₃ t₄ t₅)
    (hcov : ‖∑ j ∈ main, vecMulVec (K j).ofLp (K j).ofLp‖ ≤ H)
    (hk : ∀ p ∈ main, ∀ j, p ≠ j → |⟪K p,K j⟫_ℝ| ≤ A)
    (hv : ∀ l ∈ main, ∀ i ∈ main, |⟪V l,V i⟫_ℝ - (if i = l then 1 else 0)| ≤ R) :
    let T := 2*((B:ℝ)^2+B)
    √((Gᵀ * G).trace) ≤ T*t₁ ∧ ‖G‖ ≤ T*t₃ ∧
    (∀ l, ‖(Gᵀ).toEuclideanLin (V l)‖ ≤ T*t₂) ∧
    (∀ p ∈ main, ‖(G).toEuclideanLin (K p)‖ ≤ T*t₄) ∧
    (∀ p ∈ main, ∀ l ∈ main,
      |⟪V l,(G).toEuclideanLin (K p)⟫_ℝ -
        (2*(if p ≠ l ∧ τ ≤ S p l then 1 else 0) -
          2*(if p = l ∧ S p l ≤ -δ then 1 else 0))| ≤ T*t₅) := by
  have h₁ := initial_rival_count main block C τ x hr hc he
  have h₂ := initial_own_count main block C δ x hD he
  refine ⟨combine_frobenius Y Z (fun a b => (hy a b).1.le) (fun a => (hz a).1.le),
    combine_norm Y Z (fun a b => ((hy a b).2.1 hcov).le) (fun a => ((hz a).2.1 hcov).le),
    fun l => combine_adjoint Y Z (x l).2 (fun a b => ((hy a b).2.2.1 l).le)
      (fun a => ((hz a).2.2.1 l).le),?_,?_⟩
  · intro p hp
    exact combine_image Y Z (x p).1
      (fun a b => ((hy a b).2.2.2.1 p (hk p hp) (h₁ a b p hp)).le)
      (fun a => ((hz a).2.2.2.1 p (hk p hp) (h₂ a p)).le)
  intro p hp l hl
  rw [← initial_rival_indicator main block C τ x hc he p l hp hl,
    ← initial_own_indicator main block C δ x hD he p l hl]
  refine combine_score Y Z (x p).1 (x l).2 _ _ ?_ ?_
  · exact fun a b => ((hy a b).2.2.2.2 p l (hk p hp) (h₁ a b p hp)
      fun i => hv l hl i.val (Finset.mem_filter.mp i.property).1).le
  exact fun a => ((hz a).2.2.2.2 p l (hk p hp) (h₂ a p)
    fun i => hv l hl i.val (Finset.mem_filter.mp i.property).1).le

end CausalEraseGatesRaiseLinearAttentionRecall
