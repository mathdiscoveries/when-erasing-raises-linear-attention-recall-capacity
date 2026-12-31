/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Moderate

/-!
# Second moment estimate for a finite union with exceptional neighbours
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real



open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {m : ℕ}

/-- Integrated square inequality for the number of hits on a finite family. -/
theorem count_square (μ : Measure Ω) [IsFiniteMeasure μ] (s : Finset (Fin m))
    (E : Fin m → Set Ω) (hE : ∀ i, MeasurableSet (E i)) (c : ℝ) :
    2*c*(∑ i ∈ s, μ.real (E i)) ≤
      (∑ i ∈ s, ∑ j ∈ s, μ.real (E i ∩ E j)) + c^2*μ.real (⋃ i ∈ s, E i) := by
  let U := ⋃ i ∈ s, E i
  have hu : MeasurableSet U := MeasurableSet.biUnion s.countable_toSet (fun i _ => hE i)
  let I (a : Set Ω) := a.indicator (1 : Ω → ℝ)
  have hi (a : Set Ω) (ha : MeasurableSet a) : Integrable (I a) μ :=
    (integrable_const (1:ℝ)).indicator ha
  let f (x : Ω) := ∑ i ∈ s, I (E i) x
  let g (i : Fin m) (x : Ω) := ∑ j ∈ s, I (E i ∩ E j) x
  have hf : Integrable f μ := integrable_finsetSum _ fun i _ => hi _ (hE i)
  have hg (i) : Integrable (g i) μ :=
    integrable_finsetSum _ fun j _ => hi _ ((hE i).inter (hE j))
  have hh (x : Ω) : 2*c*f x ≤ (∑ i ∈ s, g i x) + c^2*I U x := by
    have he : (∑ i ∈ s, g i x) = (f x)^2 := by
      unfold f g
      rw [sq,Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold I
      by_cases h : x ∈ E i
      · rw [Set.indicator_of_mem h,Pi.one_apply,one_mul]
        by_cases k : x ∈ E j
        · rw [Set.indicator_of_mem (show x ∈ E i ∩ E j from ⟨h,k⟩),Set.indicator_of_mem k]
        · rw [Set.indicator_of_notMem (show x ∉ E i ∩ E j from fun a => k a.2),Set.indicator_of_notMem k]
      · rw [Set.indicator_of_notMem (show x ∉ E i ∩ E j from fun a => h a.1),Set.indicator_of_notMem h,zero_mul]
    rw [he]
    by_cases hx : x ∈ U
    · rw [show I U x = 1 from Set.indicator_of_mem hx _]
      linarith [sq_nonneg (f x-c)]
    have hx' (i) (hi : i ∈ s) : x ∉ E i :=
      fun h => hx (Set.mem_iUnion₂.mpr ⟨i,hi,h⟩)
    have h0 : f x = 0 := Finset.sum_eq_zero fun i hi => Set.indicator_of_notMem (hx' i hi) _
    simp [h0,I,hx]
  have ht := integrable_finsetSum s (fun i _ => hg i)
  have h := integral_mono (hf.const_mul (2*c)) (ht.add ((hi U hu).const_mul (c^2))) hh
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_add ht ((hi U hu).const_mul (c^2)),
    integral_const_mul,integral_finsetSum _ (fun i _ => hg i)] at h
  unfold f at h
  rw [integral_finsetSum s (fun i _ => hi _ (hE i))] at h
  unfold g I at h
  simp_rw [integral_indicator_one (hE _),integral_indicator_one hu] at h
  have he (i) : (∫ x, ∑ j ∈ s, (E i ∩ E j).indicator (1 : Ω → ℝ) x ∂μ) =
      ∑ j ∈ s, μ.real (E i ∩ E j) := by
    refine (integral_finsetSum s (fun j _ => hi _ ((hE i).inter (hE j)))).trans ?_
    unfold I
    simp_rw [integral_indicator_one ((hE i).inter (hE _))]
  simp_rw [he] at h
  exact h

end CausalEraseGatesRaiseLinearAttentionRecall
