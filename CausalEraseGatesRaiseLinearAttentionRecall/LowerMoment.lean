/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.LinearTail

/-!
# Lower bounds on the exponential series by comparison with Poisson weights
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
variable {q : ℕ} [NeZero q]

/-- Compare each denominator in the even-moment product with an exponential. -/
theorem moment_lower (u : Direction q) (p : ℕ) :
    ((2*p).factorial : ℝ) / ((2*(q:ℝ))^p * p.factorial) *
      Real.exp (-((p:ℝ)*(p-1))/q) ≤
    (∫ x : Direction q, ⟪u.val,x.val⟫_ℝ ^ (2*p) ∂spherical q) := by
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  rw [projection_even]
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.prod_range_succ]
    have hx : ((2*(p:ℝ)+1)/q) * Real.exp (-(2*(p:ℝ)/q)) ≤
        (2*(p:ℝ)+1)/((q:ℝ)+2*p) := by
      rw [Real.exp_neg,← div_eq_mul_inv,div_div]
      have he : (q:ℝ) + 2*p ≤ (q:ℝ)*Real.exp (2*(p:ℝ)/q) := by
        have ha := Real.add_one_le_exp (2*(p:ℝ)/q)
        have hb := mul_le_mul_of_nonneg_left ha hq.le
        rw [mul_add,mul_div_cancel₀ _ hq.ne',mul_one] at hb
        linarith
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) he
    refine le_trans (le_of_eq ?_) (mul_le_mul ih hx (by positivity)
      (Finset.prod_nonneg (fun _ _ => by positivity)))
    rw [Nat.mul_succ, Nat.factorial_succ (2*p+1), Nat.factorial_succ (2*p),
      Nat.factorial_succ p, pow_succ]
    push_cast
    rw [mul_mul_mul_comm _ (Real.exp _) _ (Real.exp _), ← Real.exp_add,
      show -(((p:ℝ)+1)*(p+1-1))/q = -((p:ℝ)*(p-1))/q + -(2*(p:ℝ)/q) by ring]
    congr 1
    field_simp
    ring

theorem coefficient_lower (u : Direction q) (t : ℝ) (p : ℕ) :
    (t^2 / (2*(q:ℝ)))^p / p.factorial * Real.exp (-((p:ℝ)*(p-1))/q) ≤
    (∫ x : Direction q, (t * ⟪u.val,x.val⟫_ℝ) ^ (2*p) / ((2*p).factorial : ℝ) ∂spherical q) := by
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  simp_rw [mul_pow]
  rw [integral_div, integral_const_mul]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (moment_lower u p) (by rw [pow_mul]; positivity)) (by positivity))
  rw [pow_mul, div_pow]
  have hf : 0 < ((2*p).factorial : ℝ) := by positivity
  field_simp

theorem factorial_two_sum (z : ℝ) :
    HasSum (fun p : ℕ => (p:ℝ)*(p-1) * (z^p / p.factorial)) (z^2 * Real.exp z) := by
  let f (p : ℕ) := (p:ℝ)*(p-1)*(z^p / p.factorial)
  have hf (p : ℕ) : f (p+2) = z^2 * (z^p / p.factorial) := by
    unfold f
    rw [Nat.factorial_succ (p+1),Nat.factorial_succ p,pow_add]
    push_cast
    have he : (p:ℝ)+2-1 = p+1 := by ring
    rw [he, ← show (p:ℝ)+1+1 = p+2 by ring]
    field_simp
  have h : HasSum (fun p => f (p+2)) (z^2 * Real.exp z) := by
    simp_rw [hf]
    exact (scalar_exp_sum z).mul_left _
  have hh := (hasSum_nat_add_iff (f := f) 2).mp h
  simpa [f,Finset.sum_range_succ] using hh

/-- Section 1.6. A tangent to the exponential sums exactly against the Poisson weights. -/
theorem projection_mgf_lower (u : Direction q) (t : ℝ) :
    let z := t^2 / (2*(q:ℝ))
    Real.exp (z - z^2/q) ≤
      ∫ x : Direction q, Real.exp (t * ⟪u.val,x.val⟫_ℝ) ∂spherical q := by
  intro z
  have hz : 0 ≤ z := by unfold z; positivity
  have h := (((scalar_exp_sum z).mul_left (1+z^2/q)).sub
    ((factorial_two_sum z).mul_left (1/(q:ℝ)))).mul_left (Real.exp (-(z^2/q)))
  rw [show Real.exp (-(z^2/q)) * ((1+z^2/q)*Real.exp z -
      1/(q:ℝ)*(z^2*Real.exp z)) = Real.exp (z - z^2/q) by
        rw [sub_eq_add_neg z,Real.exp_add]; ring] at h
  refine hasSum_le (fun p => le_trans ?_ (coefficient_lower u t p)) h (projection_series u t)
  have ht := Real.add_one_le_exp (z^2/q + -((p:ℝ)*(p-1))/q)
  have h' := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ Real.exp (-(z^2/q)) * (z^p / p.factorial) by positivity)
  rw [mul_right_comm (Real.exp _) _ (Real.exp _), ← Real.exp_add,
    neg_add_cancel_left] at h'
  convert! h' using 1 <;> dsimp [z] <;> ring

end CausalEraseGatesRaiseLinearAttentionRecall
