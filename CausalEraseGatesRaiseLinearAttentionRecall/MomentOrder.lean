/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.RankEstimate
public import CausalEraseGatesRaiseLinearAttentionRecall.PSD

/-!
# Unit-vector tests of second-moment bounds
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {ι α : Type} [Fintype ι] [MeasurableSpace α] {r d : ℕ} [NeZero r]

/-- Reduce the operator variance budget to tests on unit vectors. -/
theorem unit_order {M : Matrix (Fin r) (Fin r) ℝ} (hs : Mᵀ = M)
    {b : ℝ} (hb : ∀ y : Direction r, y.val.ofLp ⬝ᵥ (M *ᵥ y.val) ≤ b) :
    M ≤ b • (1 : Matrix (Fin r) (Fin r) ℝ) := by
  apply sub_nonneg.mp
  apply PosSemidef.nonneg
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨?_,fun x => ?_⟩
  · simp [IsHermitian,hs]
  let v : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 x
  obtain ⟨u,hu⟩ := unit_factor v
  have hx : x = ‖v‖ • u.val.ofLp := congrArg WithLp.ofLp hu.symm
  rw [hx,star_trivial,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,
    dotProduct_smul,mulVec_smul,dotProduct_smul,smul_dotProduct,smul_dotProduct,
    dotProduct_smul,unit_dot]
  simp only [smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left (hb u) (sq_nonneg ‖v‖)]

/-- Integrate each quadratic test separately. -/
theorem outer_moment_order (μ : Measure α) [IsProbabilityMeasure μ]
    {Y : ι → α → Matrix (Fin r) (Fin d) ℝ} {B b : ℝ}
    (hm : ∀ i, Measurable (Y i)) (hb : ∀ i t, ‖Y i t‖ ≤ B)
    (hv : ∀ y : Direction r, (∑ i, ∫ t, ‖((Y i t)ᵀ).toEuclideanLin y.val‖^2 ∂μ) ≤ b) :
    (∑ i, ∫ t, Y i t * (Y i t)ᵀ ∂μ) ≤ b • (1 : Matrix (Fin r) (Fin r) ℝ) := by
  have hi (i) := outer_integrable μ (hm i) (hb i)
  refine unit_order ?_ fun y => ?_
  · rw [transpose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_transpose μ (hi i)]
    simp
  let L : Matrix (Fin r) (Fin r) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun A => y.val.ofLp ⬝ᵥ (A *ᵥ y.val)
      map_add' := by intro A C; rw [add_mulVec,dotProduct_add]
      map_smul' := by intro a A; rw [smul_mulVec,dotProduct_smul]; rfl }
  rw [sum_mulVec,dotProduct_sum]
  refine le_trans (Finset.sum_le_sum fun i _ => le_of_eq ?_) (hv y)
  change L.toContinuousLinearMap (∫ t, Y i t * (Y i t)ᵀ ∂μ) = _
  rw [← L.toContinuousLinearMap.integral_comp_comm (hi i)]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  change y.val.ofLp ⬝ᵥ ((Y i t * (Y i t)ᵀ) *ᵥ y.val) = _
  rw [← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose]
  exact (dot_real_inner (((Y i t)ᵀ).toEuclideanLin y.val) _).trans (real_inner_self_eq_norm_sq _)

end CausalEraseGatesRaiseLinearAttentionRecall
