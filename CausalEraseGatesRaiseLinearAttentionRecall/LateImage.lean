/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.LateCap
public import CausalEraseGatesRaiseLinearAttentionRecall.Bilinear
public import CausalEraseGatesRaiseLinearAttentionRecall.LinearDeviation
public import CausalEraseGatesRaiseLinearAttentionRecall.Adaptive
public import CausalEraseGatesRaiseLinearAttentionRecall.NormBounds

/-!
# Late transpose readouts and fresh key deviations
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
open scoped InnerProductSpace RealInnerProductSpace Matrix.Norms.Frobenius
variable {r d m N : ℕ} [NeZero r] [NeZero d] {f : Fin m → Fin N}
variable {S : Sample r d N → Matrix (Fin r) (Fin d) ℝ} {L A : ℝ}

theorem late_image (L : ℝ) (j : Fin N)
    (hS : ∀ i j, Measurable fun z => S z i j)
    (hfix : ∀ z x : Sample r d N, (∀ i, i ≠ j → z i = x i) → S z = S x) :
    (sampleLaw r d N).real {z | 50*L*‖S z‖^2 <
      (r:ℝ)*(∑ b, ((S z)ᵀ *ᵥ (z j).2.val) b ^ 2)} ≤ √2*Real.exp (-(50*L)/4) := by
  let _ := spherical_probability r
  let _ := spherical_probability d
  refine fresh_section ((spherical d).prod (spherical r)) j S hfix
    (fun M => {x | 50*L*‖M‖^2 < (r:ℝ)*(∑ b, (Mᵀ *ᵥ x.2.val) b ^ 2)}) ?_ ?_ (by positivity) ?_
  · intro M
    simp only [mulVec,dotProduct,transpose_apply]
    exact measurableSet_lt measurable_const (by fun_prop)
  · simp only [Set.mem_ofPred_eq,mulVec,dotProduct,transpose_apply,Matrix.frobenius_norm_def]
    exact measurableSet_lt (by fun_prop) (by fun_prop)
  intro z
  let M := S z
  have ht : ‖M‖^2 = ((Mᵀ)ᵀ*Mᵀ).trace := by
    rw [← frobenius_norm_transpose M,frobenius_trace,Real.sq_sqrt]
    simp only [trace,diag_apply,mul_apply,transpose_apply,← sq]
    positivity
  have hp : MeasurePreserving Prod.snd ((spherical d).prod (spherical r)) (spherical r) :=
    measurePreserving_snd
  have he := image_tail Mᵀ (50*L)
  simp only [← ht,dotProduct,← sq] at he
  exact le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (hp.measure_preimage_le
    {v : Direction r | 50*L*‖M‖^2 < (r:ℝ)*(∑ b, (Mᵀ *ᵥ v.val) b ^ 2)})) he

omit [NeZero r] [NeZero d] in
theorem adjoint_energy (M : Matrix (Fin r) (Fin d) ℝ) (v : Direction r) :
    (∑ b, (Mᵀ *ᵥ v.val) b ^ 2) = ‖M.toEuclideanLin.adjoint v.val‖^2 := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  simpa using readout_energy Mᵀ v

omit [NeZero r] in
theorem fresh_key (M : Matrix (Fin r) (Fin d) ℝ) (v : Direction r)
    (ha : 0 < A) (h : 40*L ≤ (d:ℝ)*A^2) :
    (spherical d).real {k | A*√(∑ b, (Mᵀ *ᵥ v.val) b ^ 2) <
      |v.val ⬝ᵥ (M *ᵥ k.val)|} ≤ 2*Real.exp (-(20*L)) := by
  let _ := spherical_probability d
  simp_rw [adjoint_energy,Real.sqrt_sq (norm_nonneg _),adjoint_score]
  let x := M.toEuclideanLin.adjoint v.val
  by_cases hx : x = 0
  · change (spherical d).real {k | A*‖x‖ < |⟪x,k.val⟫_ℝ|} ≤ _
    simp [hx]
    positivity
  have hn := norm_pos_iff.mpr hx
  refine le_trans (measureReal_mono ?_)
    (deviation_abs x (a := A*‖x‖) (by positivity) ?_)
  · intro k he
    simp only [Set.mem_ofPred_eq] at he ⊢
    exact he.le
  nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg ‖x‖)]

end CausalEraseGatesRaiseLinearAttentionRecall
