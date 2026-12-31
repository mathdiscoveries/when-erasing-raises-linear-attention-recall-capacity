/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.ValueSection
public import CausalEraseGatesRaiseLinearAttentionRecall.EpochImages
public import CausalEraseGatesRaiseLinearAttentionRecall.FreshOverlap

/-!
# Overlap with an omitted projected value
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
theorem omitted_value_overlap (l : Fin m) (hl : l ≠ j)
    (ha : 0 < A) (hb : 2*b ≤ (r:ℝ)*A^2) :
    (sampleLaw r d m).real {x | ¬ |⟪U x l,U x j⟫_ℝ| ≤ A*(‖M x‖*‖U x l‖)} ≤
      2 * exp (-b) := by
  let _ := spherical_probability r
  let T (x : Sample r d m) := (M x,(x l).2)
  refine value_section j T
    (fun x y h e => by simp only [T,hf x y h e,e l hl])
    (fun t => {z | ¬ |⟪(t.1ᵀ).toEuclideanLin t.2.val,(t.1ᵀ).toEuclideanLin z.val⟫_ℝ| ≤
      A*(‖t.1‖*‖(t.1ᵀ).toEuclideanLin t.2.val‖)}) ?_ (by positivity) ?_
  · have hU (i) : Measurable fun x => U x i :=
      repair_eval_measurable (transpose_measurable hm) (g := fun x : Sample r d m => (x i).2) (by fun_prop)
    simp only [T,Set.mem_ofPred_eq,not_le]
    have he := (show Continuous (fun t : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        |⟪t.1,t.2⟫_ℝ|) by fun_prop).measurable.comp ((hU l).prodMk (hU j))
    simp only [Function.comp_def] at he
    refine measurableSet_lt ?_ he
    exact measurable_const.mul (hm.norm.mul (hU l).norm)
  intro x
  have h := image_overlap (M x)ᵀ (x l).2 (L := b/20) ha (by linarith)
  rw [show 20*(b/20) = b by ring,transpose_norm] at h
  simp only [readout_energy,Real.sqrt_sq (norm_nonneg _)] at h
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans h
  intro z hz
  simp only [T,Set.mem_ofPred_eq,not_le] at hz
  rw [← dot_real_inner] at hz
  exact hz
end CausalEraseGatesRaiseLinearAttentionRecall
