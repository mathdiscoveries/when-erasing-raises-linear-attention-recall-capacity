/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Subsample

/-!
# Conditioning a sum of writes on the data outside its index set
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
variable {ι α E : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace α] [AddCommMonoid E]
  (μ : Measure α) [IsProbabilityMeasure μ] (J : Finset ι)

/-- Inspect a batch sum with all data outside J held fixed. A query or
competitor in the batch can be excluded by passing the smaller set. -/
theorem sum_section (Y : (ι → α) → α → E)
    (hy : ∀ z z', (∀ i, i ∉ J → z i = z' i) → Y z = Y z')
    (P : (ι → α) → E → Prop)
    (hf : ∀ z z', (∀ i, i ∉ J → z i = z' i) → P z = P z')
    (hm : MeasurableSet {z | P z (∑ i ∈ J, Y z (z i))}) {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ z, (Measure.pi fun _ : J => μ).real {x | P z (∑ i, Y z (x i))} ≤ p) :
    (Measure.pi fun _ : ι => μ).real {z | P z (∑ i ∈ J, Y z (z i))} ≤ p := by
  refine section_bound μ Jᶜ hm hp fun z => ?_
  have hu := subsample_law μ (f := fun i : J => i.val) Subtype.val_injective
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((ENNReal.toReal_mono (measure_ne_top _ _) (hu.measure_preimage_le
      {x | P z (∑ i, Y z (x i))})).trans (h z))
  intro x hx
  let y := fun i => if i ∈ Jᶜ then z i else x i
  have he (i) (hi : i ∉ J) : y i = z i := by simp [y,hi]
  change P y (∑ i ∈ J, Y y (y i)) at hx
  change P z (∑ i : J, Y z (x i.val))
  rw [hy y z he,hf y z he] at hx
  rw [Finset.sum_coe_sort J (fun i => Y z (x i))]
  have hs : (∑ i ∈ J, Y z (y i)) = ∑ i ∈ J, Y z (x i) :=
    Finset.sum_congr rfl fun i hi => by simp [y,hi]
  rwa [hs] at hx
end CausalEraseGatesRaiseLinearAttentionRecall
