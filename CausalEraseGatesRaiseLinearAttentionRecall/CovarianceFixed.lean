/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.CovarianceTransform

/-!
# Two-sided covariance bounds at one pole, robust to a small number of deletions
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
variable {q m : ℕ} [NeZero q]

theorem projection_mass_upper (m : ℕ) (u : Direction q) :
    (Measure.pi fun _ : Fin m => spherical q).real
      {x | 3/2*(m:ℝ) ≤ ∑ i, (q:ℝ)*⟪u.val,(x i).val⟫_ℝ^2} ≤ Real.exp (-(m:ℝ)/48) := by
  let _ := spherical_probability q
  have hb := square_projection_mgf u (θ := 1/8) (by norm_num) (by norm_num)
  have hl : 1 / √(1 - 2*((1:ℝ)/8)) ≤ Real.exp (1/6) := by
    rw [← Real.log_le_iff_le_exp (by positivity),one_div, Real.log_inv,
      Real.log_sqrt (by norm_num)]
    have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (1 - 2*((1:ℝ)/8))⁻¹)
    rw [Real.log_inv] at h
    linarith
  refine (measureReal_mono ?_).trans ((projection_chernoff m (f := fun x : Direction q =>
    (1:ℝ)/8*q*⟪u.val,x.val⟫_ℝ^2) (by fun_prop) (hb.trans hl) (3/16)).trans_eq ?_)
  · intro x hx
    simp only [Set.mem_ofPred_eq,mul_assoc,← Finset.mul_sum] at hx ⊢
    linarith
  congr 1
  ring

/-- A single lower-tail event controls every retained set at the given pole. -/
theorem projection_mass_lower (m : ℕ) (u : Direction q) {θ : ℝ} (hθ : 0 < θ) :
    (Measure.pi fun _ : Fin m => spherical q).real
      {x | ∃ s : Finset (Fin m), (1-4*θ^2)*m ≤ s.card ∧
        ∑ i ∈ s, (q:ℝ)*⟪u.val,(x i).val⟫_ℝ^2 ≤ (1-8*θ)*m} ≤
      Real.exp (-(m:ℝ)*θ^2) := by
  let _ := spherical_probability q
  let Z (x : Direction q) := (q:ℝ)*⟪u.val,x.val⟫_ℝ^2
  let f (x : Direction q) := -(min 1 (θ*Z x))
  have hf : Continuous f := by unfold f Z; fun_prop
  refine (measureReal_mono ?_).trans ((projection_chernoff m hf (truncated_transform u hθ.le)
    (-θ + 4*θ^2)).trans (Real.exp_le_exp.mpr ?_))
  · rintro x ⟨s,hs,h⟩
    have h1 : ∑ i ∈ s, min 1 (θ*Z (x i)) ≤ θ*((1-8*θ)*m) := by
      refine (Finset.sum_le_sum fun i _ => min_le_right (1:ℝ) (θ*Z (x i))).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left h hθ.le
    have h2 : ∑ i ∈ sᶜ, min 1 (θ*Z (x i)) ≤ (m:ℝ)-s.card := by
      refine (Finset.sum_le_sum fun i _ => min_le_left (1:ℝ) (θ*Z (x i))).trans_eq ?_
      rw [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_compl,
        Nat.cast_sub (Finset.card_le_univ _),Fintype.card_fin]
    change (m:ℝ)*(-θ+4*θ^2) ≤ ∑ i, f (x i)
    unfold f
    rw [Finset.sum_neg_distrib,← Finset.sum_add_sum_compl s]
    linarith
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg θ)]

end CausalEraseGatesRaiseLinearAttentionRecall
