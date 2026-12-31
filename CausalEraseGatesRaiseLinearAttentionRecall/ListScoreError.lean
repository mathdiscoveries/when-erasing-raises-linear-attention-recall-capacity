/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.ResidualDecomposition

/-!
# Distinguished terms in the scalar test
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
/-- Project the residual decomposition after the test direction is chosen. -/
theorem list_score_error {q : ℝ}
    (hq : (∑ i, ∑ j, (spherical r).real {t | j ∈ L i t} * c j) ≤ q)
    (x : ι → Direction r) (y : Direction r) :
    let H (i : ι) (t : Direction r) := ∑ j ∈ L i t, (k j).val
    let Y (i : ι) (t : Direction r) := vecMulVec t.val (H i t).ofLp
    let G (x : ι → Direction r) := ∑ i, (Y i (x i) - ∫ t, Y i t ∂spherical r)
    let χ (i : ι) (t : Direction r) := ∑ j ∈ L i t, c j
    let W (i : ι) (t : Direction r) := ⟪z.val,H i t⟫_ℝ - χ i t
    let X (i : ι) (t : Direction r) := ⟪y.val,t.val⟫_ℝ • W i t
    |⟪y.val,(G x).toEuclideanLin z.val⟫_ℝ - (∑ i, ⟪y.val,(x i).val⟫_ℝ * χ i (x i))| ≤
      ‖∑ i, (X i (x i) - ∫ t, X i t ∂spherical r)‖ + q := by
  intro H Y G χ W X
  let V (i : ι) (t : Direction r) := W i t • t.val
  have h : ∃ b : EuclideanSpace ℝ (Fin r), ‖b‖ ≤ q ∧
      (G x).toEuclideanLin z.val - (∑ i, χ i (x i) • (x i).val) =
        (∑ i, (V i (x i) - ∫ t, V i t ∂spherical r)) - b :=
    residual_decomposition k L hm hl c hc z ha hz hq x
  obtain ⟨b,hb,he⟩ := h
  have hv (i t) : ⟪y.val,V i t⟫_ℝ = X i t := by
    simp [V,X,real_inner_smul_right,mul_comm]
  have hi (i) : ⟪y.val,∫ t, V i t ∂spherical r⟫_ℝ = ∫ t, X i t ∂spherical r := by
    have hh : Integrable (V i) (spherical r) :=
      residual_integrable k L hm hl c z ha hz i
    rw [← integral_inner hh]
    simp_rw [hv]
  have hc' (i) : ⟪y.val,χ i (x i) • (x i).val⟫_ℝ = ⟪y.val,(x i).val⟫_ℝ * χ i (x i) :=
    by rw [real_inner_smul_right,mul_comm]
  simp_rw [← hc',← inner_sum,← inner_sub_right,he,inner_sub_right,inner_sum,inner_sub_right,hi,hv]
  have ht := abs_real_inner_le_norm y.val b
  rw [mem_sphere_zero_iff_norm.mp y.property,one_mul] at ht
  exact (abs_sub _ _).trans (add_le_add (le_of_eq (Real.norm_eq_abs _).symm) (ht.trans hb))

end CausalEraseGatesRaiseLinearAttentionRecall
