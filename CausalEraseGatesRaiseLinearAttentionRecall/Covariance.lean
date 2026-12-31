/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Robust

/-!
# A uniform covariance estimate with an explicit deletion fraction
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory

theorem robust_covariance {q : ℕ} [NeZero q] (m : ℕ) {θ : ℝ}
    (hθ : 0 < θ) (ht : θ ≤ 1/16) :
    (Measure.pi fun _ : Fin m => spherical q).real
      {y | ¬ ∀ x : Direction q, projectionEnergy y Finset.univ x.val ≤ 2*(m:ℝ) ∧
        ∀ s : Finset (Fin m), (1-4*θ^2)*m ≤ s.card →
          (1-16*θ)*m ≤ projectionEnergy y s x.val} ≤
      ((1+θ/2)/(θ/2))^q * (2 * Real.exp (-(m:ℝ)*θ^2)) := by
  let _ := spherical_probability q
  let μ := Measure.pi fun _ : Fin m => spherical q
  let _ : IsProbabilityMeasure μ := by unfold μ; infer_instance
  let U (u : Direction q) := {y : Fin m → Direction q |
    3/2*(m:ℝ) ≤ projectionEnergy y Finset.univ u.val}
  let V (u : Direction q) := {y : Fin m → Direction q |
    ∃ s : Finset (Fin m), (1-4*θ^2)*m ≤ s.card ∧
      projectionEnergy y s u.val ≤ (1-8*θ)*m}
  obtain ⟨N,hN,hc⟩ := sphere_net q hθ
  refine (measureReal_mono (μ := μ) (s₂ := ⋃ u ∈ N, U u ∪ V u) ?_ (measure_ne_top μ _)).trans
    ((measureReal_biUnion_finset_le N _).trans ?_)
  · intro y hy
    by_contra hn
    have he (u) (hu : u ∈ N) : y ∉ U u ∪ V u :=
      fun h => hn (Set.mem_iUnion₂.mpr ⟨u,hu,h⟩)
    apply hy
    exact robust_bounds y hθ ht hc
      (fun u hu => le_of_not_ge fun h => he u hu (.inl h))
      (fun u hu s hs => le_of_not_ge fun h => he u hu (.inr ⟨s,hs,h⟩))
  calc
    _ ≤ ∑ _u ∈ N, 2*Real.exp (-(m:ℝ)*θ^2) := by
      refine Finset.sum_le_sum fun u _ => (measureReal_union_le _ _).trans ?_
      rw [two_mul]
      refine add_le_add ((projection_mass_upper m u).trans (Real.exp_le_exp.mpr ?_))
        (projection_mass_lower m u hθ)
      have h : θ^2 ≤ 1/48 := (pow_le_pow_left₀ hθ.le ht 2).trans (by norm_num)
      linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) m)]
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hN (by positivity)

/-- Robust covariance in the regime of §4.1(i). The size ratio forces
positive dimension eventually and makes the net cost negligible. -/
theorem covariance_limit {q m : ℕ → ℕ}
    (hg : Tendsto (fun n => (m n:ℝ)/q n) atTop atTop)
    {η : ℝ} (hη : η ∈ Set.Ioo (0:ℝ) 1) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n =>
      (Measure.pi fun _ : Fin (m n) => spherical (q n)).real
        {y | ¬ ∀ x : Direction (q n),
          projectionEnergy y Finset.univ x.val ≤ 2*(m n:ℝ) ∧
          ∀ s : Finset (Fin (m n)), (1-c)*m n ≤ s.card →
            (1-η)*m n ≤ projectionEnergy y s x.val}) atTop (𝓝 0) := by
  let θ := η/16
  have hθ : 0 < θ := by unfold θ; linarith [hη.1]
  have ht : θ ≤ 1/16 := by unfold θ; linarith [hη.2]
  let C := (1+θ/2)/(θ/2)
  have hq : ∀ᶠ n in atTop, 0 < q n := by
    filter_upwards [hg.eventually_gt_atTop 0] with n hn
    by_contra! hn'
    simp [Nat.eq_zero_of_le_zero hn'] at hn
  have hm : Tendsto (fun n => (m n:ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ hg
    filter_upwards [hq] with n hn
    exact div_le_self (by positivity) (by exact_mod_cast hn)
  have he := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (hm.const_mul_atTop (show 0 < θ^2/2 by positivity))).const_mul 2
  rw [mul_zero] at he
  refine ⟨4*θ^2,by positivity,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
      (Eventually.of_forall fun _ => measureReal_nonneg) ?_⟩
  filter_upwards [hq,hg.eventually_ge_atTop (log C / (θ^2/2))] with n hn h
  let _ : NeZero (q n) := ⟨hn.ne'⟩
  have ha := (div_le_div_iff₀ (by positivity : 0 < θ^2/2)
    (Nat.cast_pos.mpr hn : (0:ℝ) < q n)).mp h
  have hb := robust_covariance (q := q n) (m n) hθ ht
  rw [show 16*θ = η by unfold θ; ring] at hb
  refine hb.trans ?_
  change C ^ q n * (2 * Real.exp _) ≤ 2 * Real.exp (-(θ^2/2*m n))
  have hc : C ^ q n = Real.exp (q n*log C) := by
    rw [Real.exp_nat_mul,Real.exp_log (by unfold C; positivity)]
  rw [hc,mul_left_comm,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
  linarith

end CausalEraseGatesRaiseLinearAttentionRecall
