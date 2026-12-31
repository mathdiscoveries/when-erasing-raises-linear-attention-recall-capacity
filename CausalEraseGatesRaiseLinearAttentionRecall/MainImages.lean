/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.FreshOverlap

/-!
# Key and value readouts after deletion of a fixed set
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
variable {r d m : ℕ} [NeZero r] [NeZero d] {A L s : ℝ}

/-- Test both directions and one off-diagonal overlap for a prescribed deletion.
The error terms use the actual operator and Frobenius norms after deletion. -/
theorem main_images (I : Finset (Fin m)) (i j : Fin m)
    (hi : i ∉ I) (hj : j ∉ I) (hne : i ≠ j)
    (hs : 0 ≤ s) (ha : 0 < A) (h : 40*L ≤ (d:ℝ)*A^2) :
    (sampleLaw r d m).real {x |
      let B := ∑ l ∈ I, vecMulVec (x l).2.val (x l).1.val
      let V := (Bᵀ*B).trace
      let R := s * (‖B‖ * √V)
      let D := ∑ b, (B *ᵥ (x i).1.val) b ^ 2
      ¬ (|D - V/d| ≤ R/d ∧
        |(∑ b, (Bᵀ *ᵥ (x i).2.val) b ^ 2) - V/r| ≤ R/r ∧
        |(B *ᵥ (x i).1.val) ⬝ᵥ (B *ᵥ (x j).1.val)| ≤ A * (‖B‖ * √D))} ≤
      8 * exp (-s/4) + 2 * exp (-(20*L)) := by
  let _ := spherical_probability r
  let _ := spherical_probability d
  let _ : IsProbabilityMeasure (sampleLaw r d m) := by unfold sampleLaw; infer_instance
  let M (x : Sample r d m) := ∑ l ∈ I, vecMulVec (x l).2.val (x l).1.val
  have hc : Continuous M := continuous_finsetSum _ fun l _ =>
    rank_continuous.comp (continuous_apply l)
  have hf (k : Fin m) (hk : k ∉ I) (x y : Sample r d m)
      (he : ∀ l, l ≠ k → x l = y l) : M x = M y := by
    apply Finset.sum_congr rfl
    intro l hl
    rw [he l (by rintro rfl; contradiction)]
  have h1 := fresh_image i M hc (hf i hi) Prod.fst continuous_fst measurePreserving_fst hs
  have h2 := fresh_image i (fun x => (M x)ᵀ) hc.matrix_transpose
    (fun x y he => congrArg transpose (hf i hi x y he))
    Prod.snd continuous_snd measurePreserving_snd hs
  have h3 := fresh_overlap i j hne M hc (hf j hj) ha h
  have ht (x) : (M x*(M x)ᵀ).trace = ((M x)ᵀ*M x).trace := trace_mul_comm _ _
  simp only [transpose_norm,transpose_transpose,ht] at h2
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add ((measureReal_union_le _ _).trans (add_le_add h1 h2)) h3).trans (by linarith)))
  intro x hx
  simp only [Set.mem_union,Set.mem_ofPred_eq,M]
  by_contra! hn
  exact hx ⟨hn.1.1,hn.1.2,hn.2⟩
end CausalEraseGatesRaiseLinearAttentionRecall
