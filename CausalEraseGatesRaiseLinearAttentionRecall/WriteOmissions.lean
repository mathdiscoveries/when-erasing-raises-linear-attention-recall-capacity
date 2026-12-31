/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.WeightedSection

/-!
# Single-observation omissions after a write batch
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
variable {r d m : ℕ} (J : Finset (Fin m))
    (S G : Sample r d m → Matrix (Fin r) (Fin d) ℝ)
    (hs : Measurable S) (hg : Measurable G)
    (hf : ∀ x y, (∀ i ∉ J, x i = y i) → S x = S y ∧ G x = G y)
    (c q : ℝ)

include hs hg hf in
/-- Decomposition for (3.10) following a write epoch. Each omission
allows resampling both coordinates of the corresponding observation. -/
theorem write_omissions :
    let w := fun (x : Sample r d m) i => c - q*((x i).2.val ⬝ᵥ (G x *ᵥ (x i).1.val))
    let Y := fun x i => w x i • vecMulVec (x i).2.val (x i).1.val
    let R := fun x => S x + ∑ i ∈ J, Y x i
    ∃ M : Fin m → Sample r d m → Matrix (Fin r) (Fin d) ℝ,
      (∀ j ∈ J, Measurable (M j)) ∧
      (∀ j ∈ J, ∀ x y, (∀ i, i ≠ j → x i = y i) → M j x = M j y) ∧
      ∀ j ∈ J, ∀ x, R x = M j x + Y x j := by
  intro w Y R
  refine ⟨fun j x => S x + ∑ i ∈ J.erase j, Y x i,fun j _ => ?_,fun j hj x y h => ?_,
    fun j hj x => ?_⟩
  · refine hs.add (Finset.measurable_fun_sum _ fun i _ => ?_)
    have hw : Continuous (fun z : Matrix (Fin r) (Fin d) ℝ × (Direction d × Direction r) =>
        c - q * (z.2.2.val ⬝ᵥ (z.1 *ᵥ z.2.1.val))) := by
      simp only [dotProduct,mulVec]
      fun_prop
    exact (hw.measurable.comp (hg.prodMk (measurable_pi_apply i))).smul
      (rank_continuous.measurable.comp (measurable_pi_apply i))
  · obtain ⟨he,hg'⟩ := hf x y (fun i hi => h i (fun e => hi (e.symm ▸ hj)))
    dsimp only
    rw [he]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by
      simp only [Y,w,hg',h i (Finset.mem_erase.mp hi).1]
  simp only [R,add_assoc,Finset.sum_erase_add _ _ hj]
end CausalEraseGatesRaiseLinearAttentionRecall
