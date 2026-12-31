/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.BoundedSparse
public import CausalEraseGatesRaiseLinearAttentionRecall.RankEstimate
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# The Frobenius test for sparse repair increments
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace α] {r d : ℕ}
  (μ : Measure α) [IsProbabilityMeasure μ]

/-- Apply bounded concentration after a continuous linear map into a Hilbert space. -/
theorem bounded_embedding {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (F : E →L[ℝ] H)
    {Y : ι → α → E}
    (hm : ∀ i, Measurable (Y i)) (hi : ∀ i, Integrable (Y i) μ)
    {B N a : ℝ} (hb : ∀ i t, ‖F (Y i t)‖ ≤ B)
    (hn : (∑ i, μ.real {t | Y i t ≠ 0}) ≤ N)
    (ha : 0 < a) (hu : B ≤ a/4) (hv : N * B^2 ≤ (a/4)^2) (s : ℝ) :
    (Measure.pi fun _ : ι => μ).real {x | a*s ≤ ‖F (∑ i, (Y i (x i) - ∫ z, Y i z ∂μ))‖} ≤
      exp (1-s) * exp (5/16) := by
  have hm' (i) : Measurable (fun t => F (Y i t)) := F.continuous.measurable.comp (hm i)
  have hn' : (∑ i, μ.real {t | F (Y i t) ≠ 0}) ≤ N := by
    refine le_trans (Finset.sum_le_sum fun i _ => measureReal_mono ?_) hn
    intro t ht h
    exact ht (by simp [h])
  have hh := bounded_sparse μ hm' hb hn' ha hu hv s
  have eq (i) := F.integral_comp_comm (hi i)
  simp_rw [eq,← map_sub,← map_sum] at hh
  exact hh

/-- Transport the Frobenius estimate to the Hilbert sum of Euclidean rows. -/
theorem sparse_frobenius {Y : ι → α → Matrix (Fin r) (Fin d) ℝ}
    (hm : ∀ i, Measurable (Y i)) (hi : ∀ i, Integrable (Y i) μ)
    {B N a : ℝ} (hb : ∀ i t, √(((Y i t)ᵀ * Y i t).trace) ≤ B)
    (hn : (∑ i, μ.real {t | Y i t ≠ 0}) ≤ N)
    (ha : 0 < a) (hu : B ≤ a/4) (hv : N * B^2 ≤ (a/4)^2) (s : ℝ) :
    (Measure.pi fun _ : ι => μ).real {x | let G := ∑ i, (Y i (x i) - ∫ z, Y i z ∂μ)
      a*s ≤ √((Gᵀ*G).trace)} ≤
      exp (1-s) * exp (5/16) := by
  let L : Matrix (Fin r) (Fin d) ℝ →ₗ[ℝ] PiLp 2 (fun _ : Fin r => EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun M => WithLp.toLp 2 fun i => WithLp.toLp 2 (M i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let F := L.toContinuousLinearMap
  have hF (M) : ‖F M‖ = √((Mᵀ*M).trace) := by
    rw [PiLp.norm_eq_of_L2]
    congr 1
    change (∑ i, ‖(WithLp.toLp 2 (M i) : EuclideanSpace ℝ (Fin d))‖ ^ 2) = _
    simp only [PiLp.norm_sq_eq_of_L2,trace,diag_apply,mul_apply,transpose_apply,
      Real.norm_eq_abs,sq_abs]
    rw [Finset.sum_comm]
    simp [sq]
  have hb' (i t) : ‖F (Y i t)‖ ≤ B := (hF _).trans_le (hb i t)
  simp only [← hF]
  exact bounded_embedding μ F hm hi hb' hn ha hu hv s

/-- A unit value makes the Frobenius cost of a correction exactly the
Euclidean length of its list sum. -/
theorem sparse_rank_norm (v : Direction r) (x : EuclideanSpace ℝ (Fin d)) :
    √(((vecMulVec v.val x)ᵀ * vecMulVec v.val x).trace) = ‖x‖ := by
  rw [transpose_vecMulVec,vecMulVec_mul_vecMulVec,unit_dot,one_smul,
    PiLp.norm_eq_of_L2]
  simp [trace,vecMulVec_apply,sq]
end CausalEraseGatesRaiseLinearAttentionRecall
