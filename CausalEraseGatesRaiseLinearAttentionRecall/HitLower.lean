/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.HitCount

/-!
# A lower bound for unions with a sparse set of large intersections
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real



open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {m q : ℕ}

theorem hit_lower (s : Finset (Fin m)) (E : Fin m → Set Ω)
    (hE : ∀ i, MeasurableSet (E i))
    (R : Fin m → Fin m → Prop) [DecidableRel R]
    (hr : ∀ i ∈ s, (s.filter (R i)).card ≤ q)
    {p b : ℝ} (hp : 0 < p) (hb : 0 ≤ b) (hq : 0 < q)
    (hl : ∀ i ∈ s, p ≤ μ.real (E i))
    (hj : ∀ i ∈ s, ∀ j ∈ s, ¬R i j → μ.real (E i ∩ E j) ≤ b) :
    s.card*p / (q+s.card*b/p) ≤ μ.real (⋃ i ∈ s, E i) := by
  let c := (q:ℝ)+s.card*b/p
  have hc : 0 < c := by unfold c; positivity
  have hrow (i) (hi : i ∈ s) :
      ∑ j ∈ s, μ.real (E i ∩ E j) ≤ c*μ.real (E i) := by
    calc
      _ ≤ ∑ j ∈ s, ((if R i j then μ.real (E i) else 0) + b) := by
        refine Finset.sum_le_sum fun j h => ?_
        split
        · exact (measureReal_mono Set.inter_subset_left (measure_ne_top μ _)).trans
            (le_add_of_nonneg_right hb)
        · rw [zero_add]
          exact hj i hi j h ‹_›
      _ = ((s.filter (R i)).card:ℝ)*μ.real (E i) + s.card*b := by
        rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,
          Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul]
      _ ≤ _ := by
        unfold c
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hr i hi)
          measureReal_nonneg) ((div_mul_cancel₀ _ hp.ne').symm.le.trans
          (mul_le_mul_of_nonneg_left (hl i hi) (by positivity)))
  have hh := Finset.sum_le_sum hrow
  rw [← Finset.mul_sum] at hh
  have ht := count_square μ s E hE c
  apply (div_le_iff₀ hc).mpr
  have hs : (s.card:ℝ)*p ≤ ∑ i ∈ s, μ.real (E i) :=
    (by rw [← nsmul_eq_mul,← Finset.sum_const]; exact Finset.sum_le_sum hl)
  apply le_of_mul_le_mul_left _ hc
  linarith [mul_le_mul_of_nonneg_left hs hc.le]

end CausalEraseGatesRaiseLinearAttentionRecall
