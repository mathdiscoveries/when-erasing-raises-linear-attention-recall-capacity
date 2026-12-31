/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.ListQuadratic

/-!
# Right variance of the repair matrix
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder InnerProductSpace RealInnerProductSpace
variable {ι : Type} [Fintype ι]
  {r d m D : ℕ} [NeZero r]
  (k : Fin m → Direction d) (L : ι → Direction r → Finset (Fin m))
  (hm : ∀ i j, MeasurableSet {t | j ∈ L i t}) (hl : ∀ i t, (L i t).card ≤ D)

include hm hl in
/-- Right variance in Lemma 3.1(4), expressed via the key energy on the
eligible set. -/
theorem list_right [NeZero d] {b : ℝ}
    (I : Finset (Fin m)) {q C : ℝ} (hq : 0 ≤ q)
    (hi : ∀ i t, L i t ⊆ I)
    (hp : ∀ j ∈ I, (∑ i, (spherical r).real {t | j ∈ L i t}) ≤ q)
    (hk : ∀ z : Direction d, (∑ j ∈ I, ⟪z.val,(k j).val⟫_ℝ^2) ≤ C)
    (hv : D*(q*C) ≤ b) :
    let H (i : ι) (t : Direction r) := ∑ j ∈ L i t, (k j).val
    let Y (i : ι) (t : Direction r) := vecMulVec t.val (H i t).ofLp
    (∑ i, ∫ t, (Y i t)ᵀ * Y i t ∂spherical r) ≤ b • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  intro H Y
  let _ := spherical_probability r
  have ht (i) : Measurable (fun t => (Y i t)ᵀ) :=
    transpose_measurable (list_rank_measurable k L hm i)
  have hb (i t) : ‖(Y i t)ᵀ‖ ≤ (D:ℝ) :=
    (transpose_norm _).trans_le (list_rank_bound k L hl i t)
  suffices h : ∀ z : Direction d,
      (∑ i, ∫ t, ‖(((Y i t)ᵀ)ᵀ).toEuclideanLin z.val‖ ^ 2 ∂spherical r) ≤ b by
    simpa only [transpose_transpose] using
      outer_moment_order (spherical r) (Y := fun i t => (Y i t)ᵀ) ht hb h
  intro z
  have he (i t) : (Y i t).toEuclideanLin z.val = ⟪z.val,H i t⟫_ℝ • t.val := by
    ext j
    simp [Y,vecMulVec_mulVec,EuclideanSpace.inner_eq_star_dotProduct,mul_comm]
  simp only [transpose_transpose,he,norm_smul,Real.norm_eq_abs,
    fun t : Direction r => mem_sphere_zero_iff_norm.mp t.property,mul_one,sq_abs]
  refine (Finset.sum_le_sum (fun i _ => list_quadratic k L hm hl z i)).trans (le_trans ?_ hv)
  rw [← Finset.mul_sum,Finset.sum_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg D)
  simp_rw [← Finset.sum_mul]
  rw [← Finset.sum_subset (Finset.subset_univ I) (by
    intro j _ hj
    have h0 (i t) : j ∉ L i t := fun h => hj (hi i t h)
    simp [h0])]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hk z) hq)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hp j hj) (sq_nonneg _)

end CausalEraseGatesRaiseLinearAttentionRecall
