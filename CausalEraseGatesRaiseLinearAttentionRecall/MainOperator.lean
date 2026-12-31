/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.RankMean
public import CausalEraseGatesRaiseLinearAttentionRecall.SubsetOperator

/-!
# Main phase and key covariance estimates
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
variable {r d m : ℕ} [NeZero r] [NeZero d]

/-- The operator part of H1 for one choice of omitted blocks. -/
theorem main_operator (I : Finset (Fin m)) {a : ℝ} (ha : 128 ≤ a)
    (hr : (I.card:ℝ) / r ≤ a^2/48) (hd : (I.card:ℝ) / d ≤ a^2/48)
    (s : ℝ) :
    (sampleLaw r d m).real {x |
      a*s ≤ ‖∑ i ∈ I, vecMulVec (x i).2.val (x i).1.val‖} ≤
      4 * (r + d : ℝ) * exp (-s) := by
  let _ := spherical_probability d
  let _ := spherical_probability r
  have h := subset_operator (r := r) (d := d) (v := Prod.snd) measurePreserving_snd
    (k := Prod.fst) measurePreserving_fst I ha hr hd s
  simpa only [sampleLaw,rank_mean,smul_zero,sub_zero] using h

/-- The key condition preceding Lemma 3.2, for an arbitrary deterministic
set of indices. The bound includes the norm of the exact mean. -/
theorem keys_operator (I : Finset (Fin m)) {a : ℝ} (ha : 128 ≤ a)
    (hd : (I.card:ℝ) / d ≤ a^2/48) (s : ℝ) :
    (sampleLaw r d m).real {x |
      a*s + (I.card:ℝ)/d ≤ ‖∑ i ∈ I, vecMulVec (x i).1.val (x i).1.val‖} ≤
      4 * (d + d : ℝ) * exp (-s) := by
  let _ := spherical_probability d
  let _ := spherical_probability r
  have hk : MeasurePreserving Prod.fst ((spherical d).prod (spherical r)) (spherical d) :=
    measurePreserving_fst
  have h := subset_operator hk hk I ha hd hd s
  unfold sampleLaw
  refine (measureReal_mono ?_).trans h
  intro x hx
  rw [Set.mem_ofPred_eq] at hx ⊢
  refine le_trans ?_ (norm_sub_norm_le _ _)
  dsimp only
  rw [integral_fun_fst (fun u : Direction d => vecMulVec u.val u.val),probReal_univ,one_smul,
    projector_mean,smul_smul,norm_smul,norm_one,mul_one,
    Real.norm_of_nonneg (by positivity),mul_one_div]
  exact le_sub_iff_add_le.mpr hx
end CausalEraseGatesRaiseLinearAttentionRecall
