/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.ListIncrements
public import CausalEraseGatesRaiseLinearAttentionRecall.MomentOrder
public import CausalEraseGatesRaiseLinearAttentionRecall.SparseProjection

/-!
# Left variance of the repair matrix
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
/-- Left variance in Lemma 3.1(4). A cap bound handles dependence of
the list on its own value. -/
theorem list_left {N R b : ℝ}
    (hn : (∑ i, ∑ j, (spherical r).real {t | j ∈ L i t}) ≤ N)
    (hR : 0 ≤ R)
    (hv : N * (R * D)^2 + Fintype.card ι * (2 * exp (-(r:ℝ)*R^2/2) * (D:ℝ)^2) ≤ b) :
    let H (i : ι) (t : Direction r) := ∑ j ∈ L i t, (k j).val
    let Y (i : ι) (t : Direction r) := vecMulVec t.val (H i t).ofLp
    (∑ i, ∫ t, Y i t * (Y i t)ᵀ ∂spherical r) ≤ b • (1 : Matrix (Fin r) (Fin r) ℝ) := by
  intro H Y
  let _ := spherical_probability r
  refine outer_moment_order (spherical r) (Y := Y) (list_rank_measurable k L hm)
    (list_rank_bound k L hl) fun y => ?_
  let X (i : ι) (t : Direction r) := ⟪y.val,t.val⟫_ℝ • H i t
  have he (i t) : ((Y i t)ᵀ).toEuclideanLin y.val = X i t := by
    ext j
    simp [Y,X,transpose_vecMulVec,vecMulVec_mulVec,EuclideanSpace.inner_eq_star_dotProduct,mul_comm]
  have hx (i) : Measurable (X i) :=
    (show Continuous (fun t : Direction r => ⟪y.val,t.val⟫_ℝ) by fun_prop).measurable.smul
      (list_measurable L hm (fun j => (k j).val) i)
  have hb (i t) : ‖X i t‖ ≤ (D:ℝ) := by
    have hh := abs_real_inner_le_norm y.val t.val
    rw [mem_sphere_zero_iff_norm.mp y.property,mem_sphere_zero_iff_norm.mp t.property,
      one_mul] at hh
    unfold X
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hh).trans (list_norm k _ (hl i t))
  have ht (i) : (spherical r).real {t | R * D < ‖X i t‖} ≤ 2 * exp (-(r:ℝ)*R^2/2) := by
    refine (measureReal_mono ?_).trans (abs_cap y hR)
    intro t h
    rw [Set.mem_ofPred_eq] at h ⊢
    unfold X at h
    rw [norm_smul,Real.norm_eq_abs] at h
    exact le_of_not_gt fun he' => h.not_ge
      (mul_le_mul he'.le (list_norm k _ (hl i t)) (norm_nonneg _) hR)
  have hs := list_support (spherical r) L (Y := X) (fun i t h => by simp [X,H,h]) hn
  simp_rw [he]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    (sparse_second_moment (spherical r) (hx i) (hb i) (u := R * D)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (ht i) (sq_nonneg _))))
  rw [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  exact h.trans ((add_le_add (mul_le_mul_of_nonneg_right hs (sq_nonneg _)) le_rfl).trans hv)

end CausalEraseGatesRaiseLinearAttentionRecall
