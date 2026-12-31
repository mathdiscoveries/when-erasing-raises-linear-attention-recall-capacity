/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.FlatProjection

/-!
# Exponential rates for the two flat combination estimates
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
variable {r d m : ℕ} [NeZero r]
local notation "V" => EuclideanSpace ℝ (Fin r)

theorem flat_rates (l : ℕ) (hd : 0 < d) (hm : 0 < m)
    {y : Fin m → Direction d} (hy : ∀ x : Direction d,
      projectionEnergy y Finset.univ x.val ≤ 2*(m:ℝ))
    {T η : ℝ} (hT : 1 ≤ T) (hη : η ∈ Set.Ioo (0:ℝ) (1/2))
    (hl : (l:ℝ)/r ≤ η^2/32) :
    let C := (T+η/16/2)/(η/16/2)
    let c := η/(512*T^2)*(η^2/16)
    let μ := Measure.pi fun _ : Fin m => spherical r
    μ.real {x | ∃ a : FlatCoefficients m T,
      √(1+η) < ‖flatRows y x (ContinuousLinearMap.id ℝ V) a.val‖} ≤
        C^m * Real.exp (-c*(r*d)) ∧
    μ.real {x | ∃ (X : EuclideanSpace ℝ (Fin l) →L[ℝ] V), ‖X‖ ≤ 1 ∧
        ∃ a : FlatCoefficients m T, η < ‖flatRows y x X a.val‖} ≤
      5^(l*r)*(C^m * Real.exp (-c*(r*d))) := by
  intro C c μ
  have hr : 0 < (r:ℝ) := Nat.cast_pos.mpr (NeZero.pos r)
  have ht : 0 < T := by linarith
  have he := hη.1
  have hb := hη.2
  let θ := η/(512*T^2)*(r*d)
  have hθ : 0 < θ := by unfold θ; positivity
  have hz : η/16 ∈ Set.Ioo (0:ℝ) 1 := ⟨by positivity,by linarith⟩
  have hc : 0 < C := by unfold C; positivity
  have hv : 4*θ*(8*T^2/d/r) = η/16 := by unfold θ; field_simp; ring
  have hs : 2*θ*(8*T^2/d/r) ≤ 1/2 := by linarith
  have hR : -c*(r*d) = θ*(-(η^2/16)) := by unfold c θ; ring
  rw [hR]
  constructor
  · have hid : ‖ContinuousLinearMap.id ℝ V‖ ≤ 1 := by simp
    refine (flat_family hd hm hy hT hz hid hθ hs (Real.sqrt_nonneg (1+η))).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hθ.le))
        (pow_nonneg hc.le _))
    rw [hv,div_self hr.ne',mul_one,mul_pow,Real.sq_sqrt (by positivity)]
    linarith [mul_nonneg (sq_nonneg η) he.le,
      mul_nonneg he.le (sub_nonneg.mpr hb.le)]
  refine (flat_projection l hd hm hy hT hz hθ hs he.le).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hθ.le))
      (pow_nonneg hc.le _)) (by positivity))
  rw [hv]
  have hu := mul_le_mul_of_nonneg_left hl (show 0 ≤ 1+η/16 by positivity)
  linarith [mul_nonneg (sq_nonneg η) (sub_nonneg.mpr hb.le),sq_nonneg η,sq_nonneg (η^2)]

end CausalEraseGatesRaiseLinearAttentionRecall
