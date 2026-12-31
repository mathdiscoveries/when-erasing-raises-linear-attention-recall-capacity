/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.DilationOrder
public import CausalEraseGatesRaiseLinearAttentionRecall.MatrixMoment
public import CausalEraseGatesRaiseLinearAttentionRecall.MatrixConcentration

/-!
# Operator norm concentration for rectangular matrix sums
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
variable [Nonempty m] [Nonempty n] {J : Type} [Fintype J] [DecidableEq J]

/-- The rectangular form used for sums of rank-one writes. -/
theorem rectangular_concentration {X : J → α → Matrix m n ℝ}
    (hm : ∀ i, Measurable (X i)) (hb : ∀ i t, ‖X i t‖ ≤ 1/64)
    {S : (J → α) → Matrix m n ℝ} (he : ∀ x, S x = ∑ i, X i (x i))
    (h0 : ∀ i, (∫ t, X i t ∂μ) = 0)
    (hv : (∑ i, ∫ t, X i t * (X i t)ᵀ ∂μ) ≤ ((1:ℝ)/48) • (1 : Matrix m m ℝ))
    (hw : (∑ i, ∫ t, (X i t)ᵀ * X i t ∂μ) ≤ ((1:ℝ)/48) • (1 : Matrix n n ℝ))
    (s : ℝ) :
    (Measure.pi fun _ : J => μ).real {x | s ≤ ‖S x‖} ≤
      4 * (Fintype.card m + Fintype.card n : ℝ) * exp (-s) := by
  let D : Matrix m n ℝ →ₗ[ℝ] Matrix (m ⊕ n) (m ⊕ n) ℝ :=
    { toFun := fun Z => fromBlocks 0 Z Zᵀ 0
      map_add' := by intro U V; simp [fromBlocks_add]
      map_smul' := by intro r U; simp [fromBlocks_smul] }
  let B : Matrix m m ℝ × Matrix n n ℝ →ₗ[ℝ] Matrix (m ⊕ n) (m ⊕ n) ℝ :=
    { toFun := fun Z => fromBlocks Z.1 0 0 Z.2
      map_add' := by intro U V; simp [fromBlocks_add]
      map_smul' := by intro r U; simp [fromBlocks_smul] }
  let Y i t := D (X i t)
  have hm' (i) : Measurable (Y i) := D.continuous_of_finiteDimensional.measurable.comp (hm i)
  have hh (i t) : (Y i t).IsHermitian := by
    change (fromBlocks 0 (X i t) (X i t)ᵀ 0)ᴴ = _
    rw [conjTranspose_eq_transpose_of_trivial,fromBlocks_transpose,transpose_transpose,
      transpose_zero,transpose_zero]
    rfl
  have hb' (i t) : ‖Y i t‖ ≤ 1/32 := (dilation_norm _).2.trans (by linarith [hb i t])
  have he' (x) : D (S x) = ∑ i, Y i (x i) := by rw [he,map_sum]
  have h0' (i) : (∫ t, Y i t ∂μ) = 0 := by
    change (∫ t, D.toContinuousLinearMap (X i t) ∂μ) = 0
    have hi : Integrable (X i) μ :=
      Integrable.of_bound (hm i).aestronglyMeasurable _ (ae_of_all _ (hb i))
    rw [D.toContinuousLinearMap.integral_comp_comm hi,h0,map_zero]
  have hs (i) : (∫ t, (Y i t)^2 ∂μ) =
      B (∫ t, X i t * (X i t)ᵀ ∂μ, ∫ t, (X i t)ᵀ * X i t ∂μ) := by
    have eq (t) : (Y i t)^2 = B.toContinuousLinearMap
        (X i t * (X i t)ᵀ, (X i t)ᵀ * X i t) := by
      change (fromBlocks 0 (X i t) (X i t)ᵀ 0)^2 = fromBlocks _ 0 0 _
      simp [sq,fromBlocks_multiply]
    have hi := outer_integrable μ (hm i) (hb i)
    have hj := inner_integrable μ (hm i) (hb i)
    simp_rw [eq]
    rw [B.toContinuousLinearMap.integral_comp_comm (hi.prodMk hj),integral_pair hi hj]
    rfl
  have hv' : (∑ i, ∫ t, (Y i t)^2 ∂μ) ≤
      ((1:ℝ)/48) • (1 : Matrix (m ⊕ n) (m ⊕ n) ℝ) := by
    simp_rw [hs]
    rw [← map_sum]
    change fromBlocks _ 0 0 _ ≤ _
    rw [Prod.fst_sum,Prod.snd_sum]
    exact blocks_le_scalar hv hw
  have h := matrix_concentration μ hm' hh hb' (S := fun x => D (S x)) he' h0' hv' s
  rw [Fintype.card_sum,Nat.cast_add] at h
  exact le_trans (measureReal_mono fun x hx => le_trans hx (dilation_norm (S x)).1) h
end CausalEraseGatesRaiseLinearAttentionRecall
