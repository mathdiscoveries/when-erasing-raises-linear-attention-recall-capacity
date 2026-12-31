/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.BatchMeasurable
public import CausalEraseGatesRaiseLinearAttentionRecall.ListBounds

/-!
# Incidence tails for tests against a previous state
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

omit [NeZero r] in
theorem sum_image_energy (w : Fin m → EuclideanSpace ℝ (Fin r)) (A : Finset (Fin m))
    (hc : ∀ i ∈ A, ‖w i‖^2 ≤ C)
    (ho : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → |⟪w i,w j⟫_ℝ| ≤ E) (he : 0 ≤ E) :
    ‖∑ i ∈ A, w i‖^2 ≤ A.card*(C + A.card*E) := by
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  have h (i) (hi : i ∈ A) : ⟪w i,∑ j ∈ A, w j⟫_ℝ ≤ C + A.card*E := by
    rw [inner_sum,← Finset.add_sum_erase _ _ hi,real_inner_self_eq_norm_sq]
    refine add_le_add (hc i hi) ?_
    have hx := Finset.sum_le_sum (s := A.erase i)
      (fun j hj => (le_abs_self _).trans (ho i hi j
        (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1.symm))
    rw [Finset.sum_const,nsmul_eq_mul] at hx
    exact hx.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Finset.card_le_card (Finset.erase_subset i A)) he)
  simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum h

include hm hf hd in
theorem later_row (p : Fin m) (hp : p ∈ I) (A : Finset (Fin m)) (hA : A ⊆ J)
    (ht : 0 < τ) (hg : 0 ≤ g) (hc : 2*C*g ≤ r*τ^2) :
    (sampleLaw r d m).real {x | ‖W x p‖^2 ≤ C ∧ ∀ j ∈ A, τ ≤ ⟪W x p,V x j⟫_ℝ} ≤
      exp (-g)^A.card := by
  let _ := spherical_probability r
  let _ := spherical_probability d
  refine group_cap ((spherical d).prod (spherical r)) A
    (v := Prod.snd) measurePreserving_snd (fun x => W x p)
    (repair_eval_measurable hm (by fun_prop)) ?_ ht hg hc
  intro x y h
  simp only [hf x y (fun i hi => h i (mt (@hA i) hi)),
    h p (mt (@hA p) (Finset.disjoint_left.mp hd hp))]

include hm hf hd in
theorem later_column (j : Fin m) (hj : j ∈ J) (A : Finset (Fin m))
    (hA : A ⊆ I) (ha : 0 < A.card)
    (ht : 0 < τ) (hg : 0 ≤ g) (he : 0 ≤ E)
    (hc : 2*(C + A.card*E)*g ≤ r*τ^2) :
    (sampleLaw r d m).real {x |
      (∀ i ∈ I, ‖W x i‖^2 ≤ C) ∧
      (∀ i ∈ I, ∀ p ∈ I, i ≠ p → |⟪W x i,W x p⟫_ℝ| ≤ E) ∧
      ∀ i ∈ A, τ ≤ ⟪W x i,V x j⟫_ℝ} ≤ exp (-g)^A.card := by
  let _ := spherical_probability r
  let _ := spherical_probability d
  let _ := sampleLaw_probability r d m
  let F (x : Sample r d m) := ∑ i ∈ A, W x i
  have hF : Measurable F := Finset.measurable_fun_sum _ fun i _ =>
    repair_eval_measurable hm (by fun_prop)
  have hu (x y : Sample r d m) (h : ∀ i, i ∉ ({j} : Finset (Fin m)) → x i = y i) :
      F x = F y := by
    have H (i) (hi : i ∉ J) := h i (fun he => hi ((Finset.singleton_subset_iff.mpr hj) he))
    have hS := hf x y H
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [hS,H i (Finset.disjoint_left.mp hd (hA hi))]
  have hw : 2*(A.card*(C + A.card*E))*(A.card*g) ≤ r*(A.card*τ)^2 := by
    convert mul_le_mul_of_nonneg_left hc (sq_nonneg (A.card:ℝ)) using 1 <;> ring
  have h := group_cap ((spherical d).prod (spherical r)) {j}
    (v := Prod.snd) measurePreserving_snd F hF hu (by positivity) (by positivity) hw
  rw [Finset.card_singleton,pow_one,← mul_neg,exp_nat_mul] at h
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans h
  rintro x ⟨hh,ho,hx⟩
  refine ⟨sum_image_energy (W x) A (fun i hi => hh i (hA hi))
    (fun i hi p hp => ho i (hA hi) p (hA hp)) he,?_⟩
  intro l hl
  rw [Finset.mem_singleton.mp hl]
  unfold F
  rw [sum_inner]
  simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum hx

end CausalEraseGatesRaiseLinearAttentionRecall
