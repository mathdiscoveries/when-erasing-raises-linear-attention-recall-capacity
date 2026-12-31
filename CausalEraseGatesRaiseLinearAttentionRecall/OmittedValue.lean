/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.ValueSection
public import CausalEraseGatesRaiseLinearAttentionRecall.EpochImages

/-!
# Lower energy estimate after omitting one value
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d m : ℕ} [NeZero r] [NeZero d] (j : Fin m)
    (M : Sample r d m → Matrix (Fin r) (Fin d) ℝ)
    (hm : Measurable M)
    (hf : ∀ x y, (x j).1 = (y j).1 → (∀ i, i ≠ j → x i = y i) → M x = M y)
    {s A b : ℝ}
local notation "V" => (fun (x : Sample r d m) i => Subtype.val (Prod.snd (x i)))
local notation "U" => (fun (x : Sample r d m) i => Matrix.toEuclideanLin (Matrix.transpose (M x)) (V x i))
local notation "F" => (fun (x : Sample r d m) => Matrix.trace (Matrix.transpose (M x)*M x))

set_option maxHeartbeats 450000 in
include hm hf in
theorem omitted_value_energy (hs : 0 ≤ s) :
    (sampleLaw r d m).real {x | ¬ F x / r - s*(‖M x‖*√(F x))/r ≤ ‖U x j‖^2} ≤
      4 * exp (-s/4) := by
  let _ := sampleLaw_probability r d m
  refine value_section j M hf
    (fun B => {z | ¬ (Bᵀ*B).trace/r - s*(‖B‖*√((Bᵀ*B).trace))/r ≤
      ‖(Bᵀ).toEuclideanLin z.val‖^2}) ?_ (by positivity) ?_
  · simp only [Set.mem_ofPred_eq,not_le]
    have he : Measurable fun x => U x j :=
      repair_eval_measurable (transpose_measurable hm) (g := fun x : Sample r d m => (x j).2) (by fun_prop)
    refine measurableSet_lt (he.norm.pow_const 2) ?_
    simp only [trace,diag_apply,mul_apply,transpose_apply]
    fun_prop
  intro x
  let _ := spherical_probability r
  have h := image_deviation (M x)ᵀ hs
  rw [transpose_transpose,trace_mul_comm,transpose_norm] at h
  simp only [readout_energy] at h
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans h
  intro z hz
  simp only [Set.mem_ofPred_eq,not_le] at hz ⊢
  exact lt_abs.mpr (Or.inr (by linarith))
end CausalEraseGatesRaiseLinearAttentionRecall
