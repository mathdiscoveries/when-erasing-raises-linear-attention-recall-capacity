/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.ListIncrements
public import CausalEraseGatesRaiseLinearAttentionRecall.MomentOrder

/-!
# Average squared projection on a selected list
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

omit [Fintype ι] in
include hm hl in
/-- Use pointwise Cauchy–Schwarz before taking the inclusion probabilities. -/
theorem list_quadratic (z : Direction d) (i : ι) :
    let H (t : Direction r) := ∑ j ∈ L i t, (k j).val
    (∫ t, ⟪z.val,H t⟫_ℝ^2 ∂spherical r) ≤
      D * ∑ j, (spherical r).real {t | j ∈ L i t} * ⟪z.val,(k j).val⟫_ℝ^2 := by
  intro H
  let _ := spherical_probability r
  let f (j : Fin m) := ⟪z.val,(k j).val⟫_ℝ
  let c j := f j ^ 2
  let X (j : Fin m) := ({t | j ∈ L i t} : Set (Direction r)).indicator (fun _ => c j)
  have hj (j) : Integrable (X j) (spherical r) :=
    (integrable_const _).indicator (hm i j)
  have hme : Measurable (fun t => ⟪z.val,H t⟫_ℝ) :=
    (show Continuous (fun u : EuclideanSpace ℝ (Fin d) => ⟪z.val,u⟫_ℝ) by fun_prop).measurable.comp
      (list_measurable L hm (fun j => (k j).val) i)
  have hI : Integrable (fun t => ⟪z.val,H t⟫_ℝ^2) (spherical r) := by
    refine Integrable.of_bound (hme.pow_const 2).aestronglyMeasurable ((D:ℝ)^2)
      (ae_of_all _ fun t => ?_)
    have h := abs_real_inner_le_norm z.val (H t)
    rw [mem_sphere_zero_iff_norm.mp z.property,one_mul] at h
    simpa using pow_le_pow_left₀ (abs_nonneg _) (h.trans (list_norm k _ (hl i t))) 2
  have hJ := integrable_finsetSum Finset.univ fun j _ => hj j
  refine (integral_mono hI (hJ.const_mul (D:ℝ)) ?_).trans_eq ?_
  · intro t
    have eq : (∑ j, X j t) = ∑ j ∈ L i t, c j := by
      symm
      calc
        _ = ∑ j ∈ L i t, X j t := Finset.sum_congr rfl fun j hj =>
          (Set.indicator_of_mem (show t ∈ {u | j ∈ L i u} from hj) _).symm
        _ = _ := Finset.sum_subset (Finset.subset_univ _) fun j _ hj =>
          Set.indicator_of_notMem (show t ∉ {u | j ∈ L i u} from hj) _
    dsimp only [H]
    rw [inner_sum,eq]
    have h := Finset.sum_mul_sq_le_sq_mul_sq (L i t) (fun _ => (1:ℝ)) f
    simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hl i t)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [integral_const_mul,integral_finsetSum _ (fun j _ => hj j)]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by simp [X,c,f,integral_indicator (hm i j)]

end CausalEraseGatesRaiseLinearAttentionRecall
