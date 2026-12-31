/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.GaussianStep

/-!
# Quadratic concentration from diagonal bounds on linear transforms
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
variable {Ω ι : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [BorelSpace Ω]
    [CompactSpace Ω] [SecondCountableTopology Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem gaussian_cost {a : ℝ} (ha : 4*a ≤ 1/2) (b : ℝ) :
    Real.exp b / √(1-4*a) ≤ Real.exp (b + 2*a*(1+8*a)) := by
  have hp : 0 < 1-4*a := by linarith
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_div (by positivity) (by positivity),
    Real.log_exp,Real.log_sqrt hp.le]
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv,le_sub_iff_add_le,inv_eq_one_div,le_div_iff₀ hp] at h
  apply le_of_mul_le_mul_right _ hp
  linarith [mul_nonneg (sq_nonneg a) (show 0 ≤ 1-8*a by linarith)]

/-- Integrate the remaining coordinates one at a time, allowing an
exponential weight from the already integrated coordinates. -/
theorem gaussian_sum {z : ι → Ω → ℝ} (hz : ∀ i, Continuous (z i))
    {a : ι → ℝ} (ha : ∀ i, 4*a i ≤ 1/2)
    (s : Finset ι) {g : Ω → ℝ} (hg : Continuous g) {b : ℝ}
    (h : ∀ t : ι → ℝ, (∫ x, Real.exp (g x + ∑ i ∈ s, t i*z i x) ∂μ) ≤
      Real.exp (b + ∑ i ∈ s, a i*(t i)^2)) :
    (∫ x, Real.exp (g x + ∑ i ∈ s, (z i x)^2) ∂μ) ≤
      Real.exp (b + ∑ i ∈ s, 2*a i*(1+8*a i)) := by
  classical
  induction s using Finset.induction_on generalizing g b with
  | empty => simpa using h 0
  | @insert j s hj ih =>
    simp_rw [Finset.sum_insert hj,← add_assoc]
    apply ih (g := fun x => g x + (z j x)^2) (hg.add ((hz j).pow 2))
    intro t
    rw [add_right_comm b]
    simp_rw [fun x => add_right_comm (g x) ((z j x)^2)]
    refine (gaussian_step (g := fun x => g x + ∑ i ∈ s, t i*z i x)
      (by fun_prop) (hz j) (by linarith [ha j] : 4*a j < 1) ?_).trans
      (gaussian_cost (ha j) _)
    intro u
    have he := h (Function.update t j u)
    have hz' (x : Ω) :
        ∑ i ∈ s, Function.update t j u i*z i x = ∑ i ∈ s, t i*z i x := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (show i ≠ j from fun e => hj (e ▸ hi))]
    have ha' :
        ∑ i ∈ s, a i*(Function.update t j u i)^2 = ∑ i ∈ s, a i*(t i)^2 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (show i ≠ j from fun e => hj (e ▸ hi))]
    simp only [Finset.sum_insert hj,hz',ha',Function.update_self,← add_assoc] at he
    simp_rw [fun x => add_right_comm (g x) (u*z j x),add_right_comm b (a j * u^2)] at he
    exact he

end CausalEraseGatesRaiseLinearAttentionRecall
