/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Subsample
public import CausalEraseGatesRaiseLinearAttentionRecall.FlatLimit
public import CausalEraseGatesRaiseLinearAttentionRecall.BlockLimit

/-!
# Combining old-key, old-value and joint exceptional sets
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
variable {r d m : ℕ} [NeZero r] [NeZero d]

theorem old_union (B : Set (Sample r d m)) (C D : Set (Fin m → Direction d))
    (E : Set (Fin m → Direction r)) :
    (sampleLaw r d m).real {x | x ∈ B ∨ (fun i => (x i).1) ∈ C ∨
      (fun i => (x i).1) ∈ D ∨ (fun i => (x i).2) ∈ E} ≤
      (sampleLaw r d m).real B + ((Measure.pi fun _ : Fin m => spherical d).real C +
        ((Measure.pi fun _ : Fin m => spherical d).real D +
          (Measure.pi fun _ : Fin m => spherical r).real E)) := by
  let _ := spherical_probability r
  let _ := spherical_probability d
  let _ := sampleLaw_probability r d m
  have hk : MeasurePreserving (fun x : Sample r d m => fun i => (x i).1)
      (sampleLaw r d m) (Measure.pi fun _ : Fin m => spherical d) :=
    measurePreserving_pi _ _ (fun _ => measurePreserving_fst)
  have hv : MeasurePreserving (fun x : Sample r d m => fun i => (x i).2)
      (sampleLaw r d m) (Measure.pi fun _ : Fin m => spherical r) :=
    measurePreserving_pi _ _ (fun _ => measurePreserving_snd)
  simp only [Set.ofPred_or]
  refine (measureReal_union_le _ _).trans (add_le_add le_rfl
    ((measureReal_union_le _ _).trans (add_le_add ?_
      ((measureReal_union_le _ _).trans (add_le_add ?_ ?_)))))
  · exact ENNReal.toReal_mono (measure_ne_top _ _) (hk.measure_preimage_le C)
  · exact ENNReal.toReal_mono (measure_ne_top _ _) (hk.measure_preimage_le D)
  · exact ENNReal.toReal_mono (measure_ne_top _ _) (hv.measure_preimage_le E)

end CausalEraseGatesRaiseLinearAttentionRecall
