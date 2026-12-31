/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Trajectory

/-!
# Error propagation for the two update rules
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


variable {u v w q ρ x y z a b c e h : ℝ}

/-- Off-diagonal write overlap enters the recursion with the weight
of the queried item. The new self write is kept intact. -/
theorem overlap_cost (hw : 0 ≤ w) (hu : |u| ≤ w)
    (hv : |v-q| ≤ z) (hy : |y - u*v - (x-ρ)| ≤ z) :
    |y - (x - ρ + u*q)| ≤ z*(1+w) := by
  calc
    _ = |(y-u*v-(x-ρ)) + u*(v-q)| := by congr 1; ring
    _ ≤ _ := by
      rw [show z*(1+w) = z+w*z by ring]
      refine (abs_add_le _ _).trans (add_le_add hy ?_)
      rw [abs_mul]
      exact mul_le_mul hu hv (abs_nonneg _) hw

/-- The missing summands of the write estimate cost at most four
divided by the batch size because the repair signal has size at most two. -/
theorem write_recursion (ha : 0 ≤ a) (hρ : |ρ| ≤ 2) (hb : |b-ρ| ≤ c)
    (he : e + c + a*2 ≤ z) (hy : |y-u*v+ρ| ≤ e + |b-ρ| + a*|ρ|) :
    |x+y-u*v-(x-ρ)| ≤ z := by
  rw [show x+y-u*v-(x-ρ) = y-u*v+ρ by ring]
  exact hy.trans ((add_le_add (add_le_add_right hb _) (mul_le_mul_of_nonneg_left hρ ha)).trans he)

/-- In the old-query case the deterministic multiplier acts on the
corrected score. Its distance from one is paid on the target score. -/
theorem shrink_recursion (hq : q ∈ Set.Icc (1-h) 1) (hp : 0 ≤ q)
    (hx : |x-ρ| ≤ a) (hb : |b-ρ| ≤ c)
    (he : e + c + h*a ≤ z) (hy : |y-u*v-q*(x-b)| ≤ e) :
    |y-u*v-(x-ρ)| ≤ z := by
  have hq' : |q| ≤ 1 := by rw [abs_of_nonneg hp]; exact hq.2
  have hq'' : |q-1| ≤ h := by
    rw [abs_of_nonpos (sub_nonpos.mpr hq.2)]
    linarith [hq.1]
  have h₁ : |q*(ρ-b)| ≤ c := by
    rw [abs_mul,abs_sub_comm]
    exact (mul_le_mul hq' hb (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h₂ : |(q-1)*(x-ρ)| ≤ h*a := by
    rw [abs_mul]
    exact mul_le_mul hq'' hx (abs_nonneg _) ((abs_nonneg _).trans hq'')
  rw [show y-u*v-(x-ρ) = y-u*v-q*(x-b) + q*(ρ-b) + (q-1)*(x-ρ) by ring]
  exact (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add hy h₁)) h₂).trans he)
end CausalEraseGatesRaiseLinearAttentionRecall
