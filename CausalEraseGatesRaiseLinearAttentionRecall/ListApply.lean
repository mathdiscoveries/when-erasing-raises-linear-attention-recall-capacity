/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.ListIncrements

/-!
# Linear tests of centered list corrections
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

include hm hl in
/-- Evaluate a linear test before centering the individual repair writes. -/
theorem list_test {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Matrix (Fin r) (Fin d) ℝ →ₗ[ℝ] E) (x : ι → Direction r) :
    let H (i : ι) (t : Direction r) := ∑ j ∈ L i t, (k j).val
    let Y (i : ι) (t : Direction r) := vecMulVec t.val (H i t).ofLp
    let G (x : ι → Direction r) := ∑ i, (Y i (x i) - ∫ t, Y i t ∂spherical r)
    f (G x) = ∑ i, (f (Y i (x i)) - ∫ t, f (Y i t) ∂spherical r) := by
  intro H Y G
  have he (i) : f (∫ t, Y i t ∂spherical r) = ∫ t, f (Y i t) ∂spherical r :=
    (f.toContinuousLinearMap.integral_comp_comm (list_integrable k L hm hl i)).symm
  simp only [G,map_sum,map_sub,he]

include hm hl in
theorem list_transpose (y : Direction r) (x : ι → Direction r) :
    let H (i : ι) (t : Direction r) := ∑ j ∈ L i t, (k j).val
    let Y (i : ι) (t : Direction r) := vecMulVec t.val (H i t).ofLp
    let G (x : ι → Direction r) := ∑ i, (Y i (x i) - ∫ t, Y i t ∂spherical r)
    let X (i : ι) (t : Direction r) := ⟪y.val,t.val⟫_ℝ • H i t
    ((G x)ᵀ).toEuclideanLin y.val = ∑ i, (X i (x i) - ∫ t, X i t ∂spherical r) := by
  intro H Y G X
  let f : Matrix (Fin r) (Fin d) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun M => (Mᵀ).toEuclideanLin y.val
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  have he (i t) : f (Y i t) = X i t := by
    change ((vecMulVec t.val (H i t).ofLp)ᵀ).toEuclideanLin y.val = _
    ext j
    simp [X,transpose_vecMulVec,vecMulVec_mulVec,
      EuclideanSpace.inner_eq_star_dotProduct,mul_comm]
  have h : f (G x) = ∑ i, (f (Y i (x i)) - ∫ t, f (Y i t) ∂spherical r) :=
    list_test k L hm hl f x
  simp_rw [he] at h
  exact h

include hm hl in
theorem list_direct (z : Direction d) (x : ι → Direction r) :
    let H (i : ι) (t : Direction r) := ∑ j ∈ L i t, (k j).val
    let Y (i : ι) (t : Direction r) := vecMulVec t.val (H i t).ofLp
    let G (x : ι → Direction r) := ∑ i, (Y i (x i) - ∫ t, Y i t ∂spherical r)
    let X (i : ι) (t : Direction r) := ⟪z.val,H i t⟫_ℝ • t.val
    (G x).toEuclideanLin z.val = ∑ i, (X i (x i) - ∫ t, X i t ∂spherical r) := by
  intro H Y G X
  let f : Matrix (Fin r) (Fin d) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin r) :=
    { toFun := fun M => M.toEuclideanLin z.val
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  have he (i t) : f (Y i t) = X i t := by
    change (vecMulVec t.val (H i t).ofLp).toEuclideanLin z.val = _
    ext j
    simp [X,vecMulVec_mulVec,
      EuclideanSpace.inner_eq_star_dotProduct,mul_comm]
  have h : f (G x) = ∑ i, (f (Y i (x i)) - ∫ t, f (Y i t) ∂spherical r) :=
    list_test k L hm hl f x
  simp_rw [he] at h
  exact h

end CausalEraseGatesRaiseLinearAttentionRecall
