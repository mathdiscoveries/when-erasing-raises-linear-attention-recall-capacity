/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.LaterCaps

/-!
# Expectation and cutoff for the number of flagged pairs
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

local notation "L" => (fun (x : Sample r d m) j => dangerList D I (W x) C τ (Prod.snd (x j)))
local notation "Z" => (fun (x : Sample r d m) => ∑ j ∈ J, (Finset.card (L x j):ℝ))

include hm hf hd in
/-- Count the actual lists in (3.8), even on paths where they are truncated. -/
theorem later_count (ht : 0 < τ) (hg : 0 ≤ g) (hc : 2*C*g ≤ r*τ^2) :
    Integrable Z (sampleLaw r d m) ∧
    (∫ x, Z x ∂sampleLaw r d m) ≤ (J.card:ℝ)*(I.card*exp (-g)) := by
  classical
  let _ := sampleLaw_probability r d m
  let μ := sampleLaw r d m
  let A (j p : Fin m) := {x : Sample r d m | p ∈ L x j}
  let F (j p : Fin m) := (A j p).indicator (fun _ => (1:ℝ))
  have hA (j p) : MeasurableSet (A j p) :=
    danger_measurable D I (w := W) (v := fun x => (x j).2)
      (fun l => repair_eval_measurable hm (by fun_prop)) (by fun_prop) C τ p
  have hF (j p) : Integrable (F j p) μ := (integrable_const _).indicator (hA j p)
  have hZ : Z = fun x => ∑ j ∈ J, ∑ p ∈ I, F j p x := by
    funext x
    refine Finset.sum_congr rfl fun j _ => ?_
    have hs : L x j ⊆ I := fun p hp => (danger_mem hp).1
    rw [← Finset.sum_subset hs (f := fun p => F j p x)
      (fun p _ hp => Set.indicator_of_notMem (show x ∉ A j p from hp) _)]
    have he (p) (hp : p ∈ L x j) : F j p x = 1 :=
      Set.indicator_of_mem (show x ∈ A j p from hp) _
    rw [Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul,mul_one]
  have hi (j) : Integrable (fun x => ∑ p ∈ I, F j p x) μ :=
    integrable_finsetSum _ fun p _ => hF j p
  rw [hZ]
  refine ⟨integrable_finsetSum _ fun j _ => hi j,?_⟩
  rw [integral_finsetSum _ (fun j _ => hi j)]
  simp only [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [integral_finsetSum _ (fun p _ => hF j p)]
  refine Finset.sum_le_sum fun p hp => ?_
  unfold F
  refine (integral_indicator_one (μ := μ) (hA j p)).trans_le ?_
  have h := later_row I J S hm hf hd p hp {j} (Finset.singleton_subset_iff.mpr hj) ht hg hc
  rw [Finset.card_singleton,pow_one] at h
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans h
  intro x hx
  refine ⟨(danger_mem hx).2.1,fun i hi => ?_⟩
  rw [Finset.mem_singleton.mp hi]
  exact (danger_mem hx).2.2

include hm hf hd in
theorem later_cutoff (ht : 0 < τ) (hg : 0 ≤ g) (hc : 2*C*g ≤ r*τ^2)
     {B : ℝ} (hb : 0 < B) :
    (sampleLaw r d m).real {x | B ≤ Z x} ≤ (J.card:ℝ)*(I.card*exp (-g))/B := by
  obtain ⟨hi,he⟩ := later_count I J S hm hf hd (D := D) ht hg hc
  rw [le_div_iff₀ hb,mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg (f := Z)
    (.of_forall fun _ => Finset.sum_nonneg fun _ _ => by positivity) hi B).trans he
end CausalEraseGatesRaiseLinearAttentionRecall
