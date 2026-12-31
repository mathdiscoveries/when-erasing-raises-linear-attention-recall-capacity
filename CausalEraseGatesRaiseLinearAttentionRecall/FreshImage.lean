/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.GramBound
public import CausalEraseGatesRaiseLinearAttentionRecall.Adaptive

/-!
# Deviation with a resampled key or value
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
variable {r d m p q : ℕ} [NeZero r] [NeZero d] [NeZero q]

/-- One estimate for both directions of H2, allowing a random matrix
that is fixed when the test pair is resampled. -/
theorem measurable_fresh_image (i : Fin m) (M : Sample r d m → Matrix (Fin p) (Fin q) ℝ)
    (hm : Measurable M)
    (hf : ∀ x y, (∀ j, j ≠ i → x j = y j) → M x = M y)
    (v : Direction d × Direction r → Direction q)
    (hc : Continuous v)
    (hv : MeasurePreserving v ((spherical d).prod (spherical r)) (spherical q))
    {s : ℝ} (hs : 0 ≤ s) :
    (sampleLaw r d m).real {x | s * (‖M x‖ * √(((M x)ᵀ*M x).trace)) / q <
      |(∑ j, (M x *ᵥ (v (x i)).val) j ^ 2) - ((M x)ᵀ*M x).trace / q|} ≤
      4 * exp (-s/4) := by
  let _ := spherical_probability r
  let _ := spherical_probability d
  let _ := spherical_probability q
  refine fresh_section ((spherical d).prod (spherical r)) i M hf
    (fun B => {z | s * (‖B‖ * √((Bᵀ*B).trace)) / q <
      |(∑ j, (B *ᵥ (v z).val) j ^ 2) - (Bᵀ*B).trace / q|}) ?_ ?_ (by positivity) ?_
  · intro B
    simp only [mulVec,dotProduct]
    exact measurableSet_lt measurable_const (by fun_prop)
  · simp only [Set.mem_ofPred_eq,mulVec,dotProduct,trace,diag_apply,mul_apply,transpose_apply]
    exact measurableSet_lt (by fun_prop) (by fun_prop)
  intro x
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (hv.measure_preimage_le
    {u | s * (‖M x‖ * √(((M x)ᵀ*M x).trace)) / q <
      |(∑ j, (M x *ᵥ u.val) j ^ 2) - ((M x)ᵀ*M x).trace / q|})).trans
        (image_deviation (M x) hs)

theorem fresh_image (i : Fin m) (M : Sample r d m → Matrix (Fin p) (Fin q) ℝ)
    (hm : Continuous M)
    (hf : ∀ x y, (∀ j, j ≠ i → x j = y j) → M x = M y)
    (v : Direction d × Direction r → Direction q)
    (hc : Continuous v)
    (hv : MeasurePreserving v ((spherical d).prod (spherical r)) (spherical q))
    {s : ℝ} (hs : 0 ≤ s) :
    (sampleLaw r d m).real {x | s * (‖M x‖ * √(((M x)ᵀ*M x).trace)) / q <
      |(∑ j, (M x *ᵥ (v (x i)).val) j ^ 2) - ((M x)ᵀ*M x).trace / q|} ≤
      4 * exp (-s/4) :=
  measurable_fresh_image i M hm.measurable hf v hc hv hs

end CausalEraseGatesRaiseLinearAttentionRecall
