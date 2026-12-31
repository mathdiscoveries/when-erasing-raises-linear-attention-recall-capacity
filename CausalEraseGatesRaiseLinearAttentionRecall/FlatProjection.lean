/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.FlatFamily
public import CausalEraseGatesRaiseLinearAttentionRecall.OperatorNet

/-!
# Tail bound uniform over all flat coefficients and contractions
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
variable {r d m : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin r)
local notation "K" => EuclideanSpace ℝ (Fin d)


theorem flat_projection [NeZero r] (l : ℕ) (hd : 0 < d) (hm : 0 < m)
    {y : Fin m → Direction d} (hy : ∀ x : Direction d,
      projectionEnergy y Finset.univ x.val ≤ 2*(m:ℝ))
    {T ζ : ℝ} (hT : 1 ≤ T) (hζ : ζ ∈ Set.Ioo (0:ℝ) 1)
    {θ : ℝ} (hθ : 0 < θ) (ht : 2*θ*(8*T^2/d/r) ≤ 1/2) {A : ℝ} (ha : 0 ≤ A) :
    (Measure.pi fun _ : Fin m => spherical r).real
      {x | ∃ (X : EuclideanSpace ℝ (Fin l) →L[ℝ] V), ‖X‖ ≤ 1 ∧
        ∃ a : FlatCoefficients m T, A < ‖flatRows y x X a.val‖} ≤
      5^(l*r)*(((T+ζ/2)/(ζ/2))^m *
        Real.exp (θ*((1+4*θ*(8*T^2/d/r))*((l:ℝ)/r)-((1-ζ)*(A/2))^2))) := by
  let _ := spherical_probability r
  obtain ⟨s,hs,hc⟩ := operator_net (l := l) (r := r)
  let B (X : {X : EuclideanSpace ℝ (Fin l) →L[ℝ] V // ‖X‖ ≤ 1}) :=
    {x : Fin m → Direction r | ∃ a : FlatCoefficients m T, A/2 < ‖flatRows y x X.val a.val‖}
  refine (measureReal_mono (s₂ := ⋃ b ∈ s, B b) ?_ (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le s B).trans ?_)
  · rintro x ⟨X,hX,a,h⟩
    by_contra hn
    let L : (EuclideanSpace ℝ (Fin l) →L[ℝ] V) →ₗ[ℝ] PiLp 2 (fun _ : Fin l => K) :=
      { toFun := fun Y => flatRows y x Y a.val
        map_add' := by
          intro W Z
          apply PiLp.ext
          intro j
          simp [flatRows,inner_add_left,mul_add,add_smul,Finset.sum_add_distrib]
        map_smul' := by
          intro c W
          apply PiLp.ext
          intro j
          simp [flatRows,real_inner_smul_left,Finset.smul_sum,smul_smul,
            mul_left_comm c] }
    refine h.not_ge (operator_transfer L hc ?_ X hX)
    intro Y hY
    exact le_of_not_gt fun hh => hn (Set.mem_iUnion₂.mpr ⟨Y,hY,a,hh⟩)
  refine (Finset.sum_le_sum fun Y _ =>
    flat_family hd hm hy hT hζ Y.property hθ ht (show 0 ≤ A/2 by positivity)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have := hζ.1
  have : 0 < T := by linarith
  exact mul_le_mul_of_nonneg_right hs (by positivity)

end CausalEraseGatesRaiseLinearAttentionRecall
