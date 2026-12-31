/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.ListBias

/-!
# Direct tests of the centered repair matrix
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {ι : Type} [Fintype ι]
  {r d m D : ℕ} [NeZero r]
  (k : Fin m → Direction d) (L : ι → Direction r → Finset (Fin m))
  (hm : ∀ i j, MeasurableSet {t | j ∈ L i t}) (hl : ∀ i t, (L i t).card ≤ D)
  (c : Fin m → ℝ) (hc : ∀ j, 0 ≤ c j)
  (z : Direction d) {A : ℝ} (ha : 0 ≤ A)
  (hz : ∀ j, |⟪z.val,(k j).val⟫_ℝ - c j| ≤ A)

include hm hl hc ha hz in
/-- Separate the distinguished contributions from the centered residuals.
The remaining deterministic vector is the bias of those contributions. -/
theorem residual_decomposition {q : ℝ}
    (hq : (∑ i, ∑ j, (spherical r).real {t | j ∈ L i t} * c j) ≤ q)
    (x : ι → Direction r) :
    let H (i : ι) (t : Direction r) := ∑ j ∈ L i t, (k j).val
    let Y (i : ι) (t : Direction r) := vecMulVec t.val (H i t).ofLp
    let G (x : ι → Direction r) := ∑ i, (Y i (x i) - ∫ t, Y i t ∂spherical r)
    let χ (i : ι) (t : Direction r) := ∑ j ∈ L i t, c j
    let W (i : ι) (t : Direction r) := ⟪z.val,H i t⟫_ℝ - χ i t
    let V (i : ι) (t : Direction r) := W i t • t.val
    ∃ b : EuclideanSpace ℝ (Fin r), ‖b‖ ≤ q ∧
      (G x).toEuclideanLin z.val - (∑ i, χ i (x i) • (x i).val) =
        (∑ i, (V i (x i) - ∫ t, V i t ∂spherical r)) - b := by
  intro H Y G χ W V
  let U (i : ι) (t : Direction r) := χ i t • t.val
  refine ⟨∑ i, ∫ t, U i t ∂spherical r,(norm_sum_le _ _).trans
    ((Finset.sum_le_sum fun i _ => (list_bias L hm c hc i).2).trans hq),?_⟩
  have he : (G x).toEuclideanLin z.val = ∑ i, (⟪z.val,H i (x i)⟫_ℝ • (x i).val -
      ∫ t : Direction r, ⟪z.val,H i t⟫_ℝ • t.val ∂spherical r) :=
    list_direct k L hm hl z x
  rw [he,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : Integrable (V i) (spherical r) := residual_integrable k L hm hl c z ha hz i
  have hj : Integrable (U i) (spherical r) := (list_bias L hm c hc i).1
  have eq (t : Direction r) : ⟪z.val,H i t⟫_ℝ • t.val = V i t + U i t := by
    simp [V,W,U,sub_smul]
  simp_rw [eq,integral_add hi hj]
  change _ - U i (x i) = _
  abel

end CausalEraseGatesRaiseLinearAttentionRecall
