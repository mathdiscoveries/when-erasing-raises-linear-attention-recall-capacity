/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.FlatEvent

/-!
# Simultaneous estimate for all projection dimensions at fixed keys
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
variable {r d m : ℕ} [NeZero r]
local notation "V" => EuclideanSpace ℝ (Fin r)

theorem flat_union (hd : 0 < d) (hm : 0 < m)
    {y : Fin m → Direction d} (hy : ∀ x : Direction d,
      projectionEnergy y Finset.univ x.val ≤ 2*(m:ℝ))
    {T η κ : ℝ} (hT : 1 ≤ T) (hη : η ∈ Set.Ioo (0:ℝ) (1/2))
    (hk : κ ≤ η^2/32) (hk' : κ ≤ η/(512*T^2)*(η^2/16)/8) :
    let C := (T+η/16/2)/(η/16/2)
    let c := η/(512*T^2)*(η^2/16)
    (Measure.pi fun _ : Fin m => spherical r).real
      {x | (y,x) ∈ flatFailure r d m T η κ} ≤
      ((d:ℝ)+2)*(C^m * Real.exp (-(c/2)*(r*d))) := by
  intro C c
  let _ := spherical_probability r
  let μ := Measure.pi fun _ : Fin m => spherical r
  let _ : IsProbabilityMeasure μ := by unfold μ; infer_instance
  have hr := NeZero.pos r
  have ht : 0 < T := by linarith
  have he := hη.1
  have hc : 0 < c := by unfold c; positivity
  have hC : 0 < C := by unfold C; positivity
  let p := C^m * Real.exp (-(c/2)*(r*d))
  let s := (Finset.range (d+1)).filter fun l : ℕ => (l:ℝ) ≤ κ*(min r d:ℕ)
  let B (l : ℕ) := {x : Fin m → Direction r |
    ∃ (X : EuclideanSpace ℝ (Fin l) →L[ℝ] V), ‖X‖ ≤ 1 ∧
      ∃ a : FlatCoefficients m T, η < ‖flatRows y x X a.val‖}
  have hb (l : ℕ) (hl : l ∈ s) : μ.real (B l) ≤ p := by
    have ha := (Finset.mem_filter.mp hl).2
    have hlr : (l:ℝ)/r ≤ η^2/32 :=
      (div_le_iff₀ (by positivity)).mpr (ha.trans (mul_le_mul hk
        (by exact_mod_cast min_le_left r d) (by positivity) (by positivity)))
    have hld : (l:ℝ) ≤ c/8*d := ha.trans (mul_le_mul hk'
        (by exact_mod_cast min_le_right r d) (by positivity) (by positivity))
    refine (flat_rates (r := r) l hd hm hy hT hη hlr).2.trans ?_
    change (5:ℝ)^(l*r)*(C^m * Real.exp (-c*(r*d))) ≤ C^m * Real.exp (-(c/2)*(r*d))
    rw [mul_left_comm,show (5:ℝ)^(l*r) = Real.exp (↑(l*r)*log 5) by
      rw [Real.exp_nat_mul,Real.exp_log (by norm_num)],← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    push_cast
    have h5 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5)
    linarith [mul_le_mul_of_nonneg_left h5 (show (0:ℝ) ≤ l*r by positivity),
      mul_le_mul_of_nonneg_right hld (Nat.cast_nonneg (α := ℝ) r)]
  let A := {x : Fin m → Direction r | ∃ a : FlatCoefficients m T,
    √(1+η) < ‖flatRows y x (ContinuousLinearMap.id ℝ V) a.val‖}
  have ha : μ.real A ≤ p := by
    refine (flat_rates (r := r) 0 hd hm hy hT hη (by simp; positivity)).1.trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (show -c ≤ -(c/2) by linarith) (by positivity))) (pow_nonneg hC.le m)
  refine (measureReal_mono (μ := μ) (s₂ := A ∪ ⋃ l ∈ s, B l) ?_ (measure_ne_top μ _)).trans
    ((measureReal_union_le _ _).trans ((add_le_add ha
      ((measureReal_biUnion_finset_le s B).trans (Finset.sum_le_sum hb))).trans ?_))
  · rintro x (hx | ⟨l,hl,hx⟩)
    · exact .inl hx
    have hk1 : κ ≤ 1 := hk.trans (by
      linarith [pow_le_pow_left₀ he.le hη.2.le 2])
    have hld : (l:ℝ) ≤ d := hl.trans ((mul_le_mul hk1
        (show ((min r d:ℕ):ℝ) ≤ d by exact_mod_cast min_le_right r d)
        (by positivity) (by norm_num)).trans_eq (one_mul _))
    exact .inr (Set.mem_iUnion₂.mpr ⟨l,Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast hld)),hl⟩,hx⟩)
  rw [Finset.sum_const,nsmul_eq_mul]
  have hs : (s.card:ℝ) ≤ d+1 := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  change p + s.card*p ≤ (d+2)*p
  linarith [mul_le_mul_of_nonneg_right hs (show 0 ≤ p by unfold p; positivity)]

end CausalEraseGatesRaiseLinearAttentionRecall
