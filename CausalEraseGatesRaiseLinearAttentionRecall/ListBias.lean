/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.ListApply

/-!
# Residual coefficients and distinguished-key bias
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

omit [Fintype ι] in
include hm hc in
/-- Price the subtracted mean in the scalar and direct tests using
the total inclusion probabilities of the distinguished indices. -/
theorem list_bias (i : ι) :
    let χ (t : Direction r) := ∑ j ∈ L i t, c j
    Integrable (fun t : Direction r => χ t • t.val) (spherical r) ∧
      ‖∫ t : Direction r, χ t • t.val ∂spherical r‖ ≤
        ∑ j, (spherical r).real {t | j ∈ L i t} * c j := by
  intro χ
  let _ := spherical_probability r
  let X (j : Fin m) := ({t | j ∈ L i t} : Set (Direction r)).indicator (fun _ => c j)
  have hi (j) : Integrable (X j) (spherical r) :=
    (integrable_const _).indicator (hm i j)
  have he (t : Direction r) : ‖χ t • t.val‖ = ∑ j, X j t := by
    rw [norm_smul,mem_sphere_zero_iff_norm.mp t.property,mul_one,Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun j _ => hc j)]
    calc
      _ = ∑ j ∈ L i t, X j t := Finset.sum_congr rfl fun j hj =>
        (Set.indicator_of_mem (show t ∈ {u | j ∈ L i u} from hj) _).symm
      _ = _ := Finset.sum_subset (Finset.subset_univ _) fun j _ hj =>
        Set.indicator_of_notMem (show t ∉ {u | j ∈ L i u} from hj) _
  constructor
  · have hme : Measurable (fun t : Direction r => χ t • t.val) :=
      (list_measurable L hm c i).smul measurable_subtype_coe
    apply (integrable_norm_iff hme.aestronglyMeasurable).mp
    simp_rw [he]
    exact integrable_finsetSum _ fun j _ => hi j
  · refine (norm_integral_le_integral_norm _).trans ?_
    simp_rw [he]
    rw [integral_finsetSum _ (fun j _ => hi j)]
    refine Finset.sum_le_sum fun j _ => ?_
    simp [X,integral_indicator (hm i j)]

variable
  (z : Direction d) {A : ℝ} (ha : 0 ≤ A)
  (hz : ∀ j, |⟪z.val,(k j).val⟫_ℝ - c j| ≤ A)

omit [NeZero r] [Fintype ι] in
include hm in
theorem residual_measurable (i : ι) :
    Measurable (fun t => ⟪z.val,∑ j ∈ L i t, (k j).val⟫_ℝ - ∑ j ∈ L i t, c j) := by
  have hh := list_measurable L hm (fun j => (k j).val) i
  have he : Continuous (fun u : EuclideanSpace ℝ (Fin d) => ⟪z.val,u⟫_ℝ) := by fun_prop
  exact (he.measurable.comp hh).sub (list_measurable L hm c i)

omit [Fintype ι] in
include hm hl ha hz in
theorem residual_integrable (i : ι) :
    let H (t : Direction r) := ∑ j ∈ L i t, (k j).val
    let W (t : Direction r) := ⟪z.val,H t⟫_ℝ - ∑ j ∈ L i t, c j
    Integrable (fun t : Direction r => W t • t.val) (spherical r) := by
  intro H W
  let _ := spherical_probability r
  have h : Measurable (fun t : Direction r => W t • t.val) :=
    (residual_measurable k L hm c z i).smul measurable_subtype_coe
  refine Integrable.of_bound h.aestronglyMeasurable (D*A) (ae_of_all _ fun t => ?_)
  rw [norm_smul,mem_sphere_zero_iff_norm.mp t.property,mul_one,Real.norm_eq_abs]
  exact list_residual k z c _ (hl i t) ha hz

end CausalEraseGatesRaiseLinearAttentionRecall
