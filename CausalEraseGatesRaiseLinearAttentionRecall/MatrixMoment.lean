/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.TraceIntegral

/-!
# Integrability of the two rectangular matrix second moments
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]

theorem transpose_norm (X : Matrix m n ℝ) : ‖Xᵀ‖ = ‖X‖ := by
  rw [← conjTranspose_eq_transpose_of_trivial,l2_opNorm_conjTranspose]

omit [DecidableEq m] [DecidableEq n] in
theorem transpose_measurable {X : α → Matrix m n ℝ} (hm : Measurable X) :
    Measurable (fun t => (X t)ᵀ) :=
  (continuous_id.matrix_transpose (m := m) (n := n) (R := ℝ)).measurable.comp hm

theorem outer_integrable {X : α → Matrix m n ℝ} {b : ℝ}
    (hm : Measurable X) (hb : ∀ t, ‖X t‖ ≤ b) :
    Integrable (fun t => X t * (X t)ᵀ) μ := by
  have hc : Continuous (fun Z : Matrix m n ℝ => Z * Zᵀ) :=
    continuous_id.matrix_mul continuous_id.matrix_transpose
  refine Integrable.of_bound (hc.measurable.comp hm).aestronglyMeasurable (b*b)
    (ae_of_all _ fun t => ?_)
  exact (l2_opNorm_mul _ _).trans (by
    rw [transpose_norm]
    exact mul_self_le_mul_self (norm_nonneg _) (hb t))

theorem inner_integrable {X : α → Matrix m n ℝ} {b : ℝ}
    (hm : Measurable X) (hb : ∀ t, ‖X t‖ ≤ b) :
    Integrable (fun t => (X t)ᵀ * X t) μ := by
  simpa only [transpose_transpose] using outer_integrable μ (transpose_measurable hm)
    (fun t => (transpose_norm _).le.trans (hb t))
end CausalEraseGatesRaiseLinearAttentionRecall
