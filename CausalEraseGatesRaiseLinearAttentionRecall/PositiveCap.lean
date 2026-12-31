/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.CovarianceTransform

/-!
# A robust one-sided cap by a truncated second moment transform
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
variable {q m : ℕ} [NeZero q]

theorem positive_transform (u : Direction q) :
    (∫ x : Direction q, Real.exp (-(min 1 ((1/3)*((q:ℝ)*(max ⟪u.val,x.val⟫_ℝ 0)^2)))) ∂spherical q) ≤ Real.exp (-(1/14)) := by
  let _ := spherical_probability q
  let f (a : ℝ) := Real.exp (-(min 1 ((1/3)*((q:ℝ)*a^2))))
  have hc : Continuous f := by unfold f; fun_prop
  have he (a : ℝ) : f (max a 0) + f (max (-a) 0) = 1 + f a := by
    rcases le_total a 0 with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
      simp [f]
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
      simp [f,add_comm]
  have hr := integral_rotate (q := q) (LinearIsometryEquiv.neg ℝ)
    (fun x => f (max ⟪u.val,x⟫_ℝ 0)) (by fun_prop)
  have hn (x : EuclideanSpace ℝ (Fin q)) : LinearIsometryEquiv.neg ℝ x = -x := rfl
  simp only [hn,inner_neg_right] at hr
  have h : (∫ x : Direction q, f (max ⟪u.val,x.val⟫_ℝ 0) + f (max (-⟪u.val,x.val⟫_ℝ) 0)
      ∂spherical q) = ∫ x : Direction q, 1 + f ⟪u.val,x.val⟫_ℝ ∂spherical q := by
    simp_rw [he]
  rw [integral_add (sphere_integrable (by fun_prop)) (sphere_integrable (by fun_prop)),
    integral_add (integrable_const _) (sphere_integrable (by fun_prop)),integral_const,
    probReal_univ,one_smul] at h
  have hb : (∫ x : Direction q, f ⟪u.val,x.val⟫_ℝ ∂spherical q) ≤ Real.exp (-(1/6)) := by
    refine (truncated_transform u (by norm_num : (0:ℝ) ≤ 1/3)).trans_eq ?_
    congr 1
    ring
  change (∫ x : Direction q, f (max ⟪u.val,x.val⟫_ℝ 0) ∂spherical q) ≤ _
  linarith [negative_exp_bound (by norm_num : (0:ℝ) ≤ 1/6), Real.add_one_le_exp (-(1/14))]

theorem positive_cap (m : ℕ) (u : Direction q) :
    (Measure.pi fun _ : Fin m => spherical q).real
      {x | ∃ s : Finset (Fin m), (1-1/20)*(m:ℝ) ≤ s.card ∧
        ∀ i ∈ s, ⟪u.val,(x i).val⟫_ℝ < 1/(8*√q)} ≤ Real.exp (-(m:ℝ)/112) := by
  let _ := spherical_probability q
  let f (x : Direction q) := min 1 ((1/3)*((q:ℝ)*(max ⟪u.val,x.val⟫_ℝ 0)^2))
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  refine (measureReal_mono ?_).trans ((projection_chernoff m (f := fun x => -f x)
    (by unfold f; fun_prop) (positive_transform u) (-(1/16))).trans_eq ?_)
  · rintro x ⟨s,hs,h⟩
    have h₁ : ∑ i ∈ s, f (x i) ≤ s.card*(1/192:ℝ) := by
      refine (Finset.sum_le_sum (g := fun _ => (1/192:ℝ)) ?_).trans_eq (by simp)
      intro i hi
      refine (min_le_right _ _).trans ?_
      have hu : max ⟪u.val,(x i).val⟫_ℝ 0 ≤ 1/(8*√q) := max_le (h i hi).le (by positivity)
      calc
        _ ≤ (1/3)*((q:ℝ)*(1/(8*√q))^2) := by gcongr
        _ = _ := by rw [div_pow,mul_pow,Real.sq_sqrt hq.le]; field_simp; ring
    have h₂ : ∑ i ∈ sᶜ, f (x i) ≤ (m:ℝ)-s.card := by
      refine (Finset.sum_le_sum fun i _ => show f (x i) ≤ 1 from min_le_left _ _).trans_eq ?_
      rw [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_compl,
        Nat.cast_sub (Finset.card_le_univ _),Fintype.card_fin]
    change (m:ℝ)*(-(1/16)) ≤ ∑ i, -f (x i)
    rw [Finset.sum_neg_distrib,← Finset.sum_add_sum_compl s]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  · congr 1
    ring

end CausalEraseGatesRaiseLinearAttentionRecall
