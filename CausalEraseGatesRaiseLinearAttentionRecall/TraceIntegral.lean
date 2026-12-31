/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.TracePair
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Integrability of exponential weights for bounded matrix sums
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {A B X Y P : Matrix ι ι ℝ}
open MeasureTheory
variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

theorem exp_measurable {S : α → Matrix ι ι ℝ} {b : ℝ} (hm : Measurable S)
    (hh : ∀ x, (S x).IsHermitian) (hb : ∀ x, ‖S x‖ ≤ b) :
    Measurable (fun x => cfc Real.exp (S x)) := by
  let D := {A : Matrix ι ι ℝ | A.IsHermitian ∧ ‖A‖ ≤ b}
  have he : Continuous (fun z : D => cfc Real.exp z.val) := by
    refine Continuous.cfc' (isCompact_Icc (a := -b) (b := b)) _
      continuous_subtype_val ?_ continuous_exp.continuousOn (fun z => z.property.1.isSelfAdjoint)
    intro z t ht
    exact abs_le.mp ((spectrum.norm_le_norm_of_mem ht).trans z.property.2)
  let F : α → D := fun x => ⟨S x,hh x,hb x⟩
  have hf : Measurable F := Measurable.subtype_mk hm
  exact he.measurable.comp hf

theorem weight_integrable {S Z : α → Matrix ι ι ℝ} {b c : ℝ}
    (hm : Measurable S) (hh : ∀ x, (S x).IsHermitian) (hb : ∀ x, ‖S x‖ ≤ b)
    (hz : Measurable Z) (hc : ∀ x, ‖Z x‖ ≤ c) :
    Integrable (fun x => (Z x * cfc Real.exp (S x)).trace) μ := by
  let L := (traceLinearMap ι ℝ ℝ).toContinuousLinearMap
  have he : Measurable (fun x => L (Z x * cfc Real.exp (S x))) :=
    L.continuous.measurable.comp (hz.mul (exp_measurable hm hh hb))
  refine Integrable.of_bound he.aestronglyMeasurable (‖L‖ * (c * exp b)) ?_
  filter_upwards with x
  refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul (hc x) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hc x)))) (norm_nonneg _))
  refine norm_cfc_le (exp_pos b).le fun t ht => ?_
  rw [Real.norm_of_nonneg (exp_pos _).le]
  exact exp_le_exp.mpr ((le_abs_self t).trans ((spectrum.norm_le_norm_of_mem ht).trans (hb x)))

theorem compensated_norm (hx : ‖X‖ ≤ 1/32) : ‖X + (24:ℝ) • X^2‖ ≤ 1 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 24)]
  have he := (norm_pow_le X 2).trans (pow_le_pow_left₀ (norm_nonneg X) hx 2)
  linarith
end CausalEraseGatesRaiseLinearAttentionRecall
