/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.OmitFactor
public import CausalEraseGatesRaiseLinearAttentionRecall.FactorPrefix

/-!
# Probability of a fresh-key score error in the old part of the memory
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d m : ℕ} [NeZero r] [NeZero d] {a B E : ℝ}
    (S : Sample r d m → Matrix (Fin r) (Fin d) ℝ)
    (i : Fin m) (hs : Measurable S)
    (hf : ∀ x y, (∀ t, t ≠ i → x t = y t) → (x i).2 = (y i).2 → S x = S y)
    (ha : 0 ≤ a)
local notation "U" => (fun (x : Sample r d m) j => Matrix.toEuclideanLin (Matrix.transpose (S x)) (Subtype.val (Prod.snd (x j))))
local notation "K" => (fun (x : Sample r d m) => Subtype.val (Prod.fst (x i)))

include hs hf ha in
theorem key_factor_test (P : Sample r d m → Matrix (Fin d) (Fin d) ℝ)
    (hp : Measurable P)
    (hfix : ∀ x y, (∀ t, t ≠ i → x t = y t) → (x i).2 = (y i).2 → P x = P y)
    (j : Fin m) :
    (sampleLaw r d m).real {x |
      ¬ |⟪((P x)ᵀ).toEuclideanLin (U x j),K x⟫_ℝ| ≤ a*‖((P x)ᵀ).toEuclideanLin (U x j)‖} ≤
      2*exp (-(d:ℝ)*a^2/2) := by
  refine key_test i (fun x => ((P x)ᵀ).toEuclideanLin (U x j)) ?_ ?_ ha
  · have h := repair_eval_measurable (transpose_measurable (factor_mul_measurable hs hp))
      (show Measurable fun x : Sample r d m => (x j).2 by fun_prop)
    simpa only [transpose_mul,euclidean_mul] using h
  · intro x y h h'
    have hv : (x j).2 = (y j).2 := by
      by_cases he : j = i
      · subst j; exact h'
      rw [h j he]
    simp only [hfix x y h h',hf x y h h',hv]

include hs hf ha in
/-- The test value can be the value at the queried key. The assumptions
on the prefix and suffix only withhold the queried key. -/
theorem fresh_omitted_score (L R : Sample r d m → Matrix (Fin d) (Fin d) ℝ)
    (hl : Measurable L) (hr : Measurable R)
    (hfix : ∀ x y, (∀ t, t ≠ i → x t = y t) → (x i).2 = (y i).2 →
      L x = L y ∧ R x = R y) (b : Sample r d m → ℝ) (B E : ℝ) :
    let P := fun x => L x * (1-b x • vecMulVec (K x) (K x)) * R x
    (sampleLaw r d m).real {x | ¬ ∀ j,
      ‖L x‖ ≤ 1 → ‖R x‖ ≤ 1 → ‖L x*R x-1‖ ≤ E → b x ∈ Set.Icc (0:ℝ) B →
      |⟪(x j).2.val,(S x*P x).toEuclideanLin (K x)⟫_ℝ -
        ⟪(x j).2.val,(S x).toEuclideanLin (K x)⟫_ℝ| ≤
          a*(E*‖U x j‖) + B*(a*‖U x j‖)} ≤
      m*(2*exp (-(d:ℝ)*a^2/2) + 2*exp (-(d:ℝ)*a^2/2)) := by
  let _ := sampleLaw_probability r d m
  intro P
  refine failure_all fun j => ?_
  have h₁ := key_factor_test S i hs hf ha L hl (fun x y h h' => (hfix x y h h').1) j
  have h₂ := key_factor_test S i hs hf ha (fun x => L x * R x - 1)
    ((factor_mul_measurable hl hr).sub measurable_const) (fun x y h h' => by
      rw [(hfix x y h h').1,(hfix x y h h').2]) j
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (failure_pair h₁ h₂)
  intro x hx h
  apply hx
  intro hL hR he hb
  have ht := omitted_score (L x) (R x) (x i).1 (U x j) hL hR he ha hb (by
    intro M hM
    rcases hM with hM|hM
    · exact hM.symm ▸ h.1
    · change M = _ at hM
      exact hM.symm ▸ h.2)
  rw [euclidean_mul]
  simp only [← conjTranspose_eq_transpose_of_trivial,Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_left] at ht ⊢
  exact ht
end CausalEraseGatesRaiseLinearAttentionRecall
