/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.CenteredProduct

/-!
# Hilbert space tests for deviations of the erase product
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
variable {r d : ℕ}

theorem test_embedding (P : Matrix (Fin d) (Fin d) ℝ) :
    ∃ F : Matrix (Fin r) (Fin d) ℝ →L[ℝ] PiLp 2 (fun _ : Fin r => EuclideanSpace ℝ (Fin d)),
    ∀ M, ‖F M‖ = √(((M*P)ᵀ*(M*P)).trace) := by
  let G : Matrix (Fin r) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin r) (Fin d) ℝ :=
    { toFun := fun M => M*P
      map_add' := fun _ _ => Matrix.add_mul _ _ _
      map_smul' := by intro a M; rw [Matrix.smul_mul]; rfl }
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
  exact ⟨F.comp G.toContinuousLinearMap,fun M => hF (M*P)⟩

/-- The clipped projector is bounded even off the good event used
to estimate deviations of its scalar coefficient. -/
theorem factor_integrable [NeZero d] {b : Direction d → ℝ} (hm : Measurable b)
    (ht : ∀ k, b k ∈ Set.Icc (0:ℝ) 1) :
    let Y := fun k : Direction d => b k • vecMulVec k.val k.val
    Measurable Y ∧ Integrable Y (spherical d) := by
  let _ := spherical_probability d
  intro Y
  have hy : Measurable Y := hm.smul (rank_continuous.measurable.comp
    (measurable_id.prodMk measurable_id))
  refine ⟨hy,Integrable.of_bound hy.aestronglyMeasurable 1 (ae_of_all _ fun k => ?_)⟩
  unfold Y
  rw [norm_smul,Real.norm_of_nonneg (ht k).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (ht k).2).trans (rank_norm k k)
end CausalEraseGatesRaiseLinearAttentionRecall
