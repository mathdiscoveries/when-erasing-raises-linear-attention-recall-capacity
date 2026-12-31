/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.RepairSection

/-!
# Resampling a single value while retaining its key
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
variable {r d m : ℕ} [NeZero r] [NeZero d]

/-- Hold out one value, allowing its key to affect the frozen data. -/
theorem value_section {α : Type} (j : Fin m) (F : Sample r d m → α)
    (hf : ∀ x y, (x j).1 = (y j).1 → (∀ i, i ≠ j → x i = y i) → F x = F y)
    (E : α → Set (Direction r))
    (hm : MeasurableSet {x | (x j).2 ∈ E (F x)}) {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ x, (spherical r).real (E (F x)) ≤ p) :
    (sampleLaw r d m).real {x | (x j).2 ∈ E (F x)} ≤ p := by
  let _ := spherical_probability r
  apply repair_section {j} hm hp
  intro z
  let t : ↥({j} : Finset (Fin m)) := ⟨j,Finset.mem_singleton_self _⟩
  have he := (measurePreserving_eval
    (fun _ : ↥({j} : Finset (Fin m)) => spherical r) t).measure_preimage_le (E (F z))
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((ENNReal.toReal_mono (measure_ne_top _ _) he).trans (h z))
  intro x hx
  let y : Sample r d m := fun i => ((z i).1,
    if hi : i ∈ ({j} : Finset (Fin m)) then x ⟨i,hi⟩ else (z i).2)
  have hy : F y = F z := hf _ _ rfl (fun i hi => by simp [y,hi])
  change (y j).2 ∈ E (F y) at hx
  rw [hy] at hx
  change x t ∈ E (F z)
  simpa [y,t] using hx
end CausalEraseGatesRaiseLinearAttentionRecall
