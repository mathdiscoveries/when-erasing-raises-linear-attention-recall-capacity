/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.LaterCaps

/-!
# Short lists using the preceding state
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d m D : ℕ} [NeZero r] [NeZero d]
    (I J : Finset (Fin m)) (S : Sample r d m → Matrix (Fin r) (Fin d) ℝ)
    (hm : Measurable S)
    (hf : ∀ x y, (∀ i, i ∉ J → x i = y i) → S x = S y)
    (hd : Disjoint I J)
    {C E τ g : ℝ}
local notation "W" => (fun (x : Sample r d m) i => Matrix.toEuclideanLin (S x)
  (Subtype.val (Prod.fst (x i))))
local notation "V" => (fun (x : Sample r d m) j => Subtype.val (Prod.snd (x j)))

include hd in
theorem cross_subset (A : Finset (Fin m)) (hA : A ⊆ J) {i} (hi : i ∈ I) : i ∉ A :=
  fun h => Finset.disjoint_left.mp hd hi (hA h)

include hm hf hd in
/-- Simultaneous row and column counts for a later epoch. Independence
is used only between the preceding state and the next batch. -/
theorem later_short (hD : 0 < D) (ht : 0 < τ) (hg : 0 ≤ g) (he : 0 ≤ E)
    (hc : 2*(C + D*E)*g ≤ r*τ^2) :
    (sampleLaw r d m).real {x | ¬ (
      (∀ i ∈ I, ‖W x i‖^2 ≤ C) →
      (∀ i ∈ I, ∀ p ∈ I, i ≠ p → |⟪W x i,W x p⟫_ℝ| ≤ E) →
      (∀ i ∈ I, (J.filter fun j => τ ≤ ⟪W x i,V x j⟫_ℝ).card < D) ∧
      (∀ j ∈ J, (I.filter fun i => τ ≤ ⟪W x i,V x j⟫_ℝ).card < D))} ≤
      (m:ℝ)*((m:ℝ)^D*(exp (-g)^D + exp (-g)^D)) := by
  let _ := sampleLaw_probability r d m
  let P (x : Sample r d m) (i : Fin m) (A : Finset (Fin m)) :=
    (i ∈ I ∧ A ⊆ J ∧ ‖W x i‖^2 ≤ C ∧ ∀ j ∈ A, τ ≤ ⟪W x i,V x j⟫_ℝ) ∨
    (i ∈ J ∧ A ⊆ I ∧ (∀ k ∈ I, ‖W x k‖^2 ≤ C) ∧
      (∀ k ∈ I, ∀ p ∈ I, k ≠ p → |⟪W x k,W x p⟫_ℝ| ≤ E) ∧
      ∀ j ∈ A, τ ≤ ⟪W x j,V x i⟫_ℝ)
  have h₁ : 2*C*g ≤ r*τ^2 := by
    refine le_trans ?_ hc
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (list_union _ P (by positivity) ?_)
  · intro x hx
    by_contra h
    apply hx
    intro hE hO
    constructor
    · intro i hi
      by_contra! he'
      obtain ⟨A,hA,ha⟩ := Finset.exists_subset_card_eq he'
      have hj := hA.trans (Finset.filter_subset _ _)
      exact h ⟨i,A,cross_subset I J hd A hj hi,ha,
        Or.inl ⟨hi,hj,hE i hi,fun j h => (Finset.mem_filter.mp (hA h)).2⟩⟩
    intro i hi
    by_contra! he'
    obtain ⟨A,hA,ha⟩ := Finset.exists_subset_card_eq he'
    have hj := hA.trans (Finset.filter_subset _ _)
    exact h ⟨i,A,cross_subset J I hd.symm A hj hi,ha,
      Or.inr ⟨hi,hj,hE,hO,fun j h => (Finset.mem_filter.mp (hA h)).2⟩⟩
  intro i A _ ha
  unfold P
  rw [Set.ofPred_or,← ha]
  apply (measureReal_union_le _ _).trans
  apply add_le_add
  · by_cases h : i ∈ I ∧ A ⊆ J
    · simp only [h.1,h.2,true_and]
      exact later_row I J S hm hf hd i h.1 A h.2 ht hg h₁
    simp only [← and_assoc,h, false_and,Set.ofPred_false,measureReal_empty]
    positivity
  by_cases h : i ∈ J ∧ A ⊆ I
  · simp only [h.1,h.2,true_and]
    exact later_column I J S hm hf hd i h.1 A h.2
        (ha.symm ▸ hD) ht hg he (by rwa [ha])
  simp only [← and_assoc,h,false_and,Set.ofPred_false,measureReal_empty]
  positivity

end CausalEraseGatesRaiseLinearAttentionRecall
