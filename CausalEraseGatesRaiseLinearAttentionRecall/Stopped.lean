/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.CrossSum

/-!
# The stopped martingale estimate for H1
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
variable {r d m : ℕ} [NeZero r] [NeZero d]

/-- One fixed time in the simultaneous martingale estimate for H1. -/
theorem crossSum_tail (I : Finset (Fin m)) (t : ℕ) (ht : t ≤ m)
    (hm : (m:ℝ) ≤ (r:ℝ)*d) {a : ℝ} (ha : 0 < a)
    (hv : (m:ℝ)*8 ≤ (a/4)^2) (s : ℝ) :
    (sampleLaw r d m).real {x | a*s ≤ ‖crossSum I t x‖} ≤
      (exp (1-s) + m * (2 * (√2 * exp (-(a/16))))) * exp (5/16) := by
  let _ := spherical_probability r
  let _ := spherical_probability d
  let μ := (spherical d).prod (spherical r)
  let p := 2 * (√2 * exp (-(a/16)))
  have hp : 0 ≤ p := by unfold p; positivity
  have ht' : (t:ℝ) ≤ m := by exact_mod_cast ht
  refine (vector_concentration μ (crossSum I) t (fun n _ => crossSum_measurable I n)
    (fun x => by simp [crossSum]) (fun _ => 8) (fun _ _ => by norm_num) ha hp ?_ ?_ s).trans ?_
  · simpa using (mul_le_mul_of_nonneg_right ht' (by norm_num : (0:ℝ) ≤ 8)).trans hv
  · intro n hn
    let i : Fin m := ⟨n,hn.trans_le ht⟩
    refine ⟨i,fun x => ?_⟩
    let B := if i ∈ I then cutSum I i.val x else 0
    have hb : (Bᵀ*B).trace ≤ 2 * ((r:ℝ)*d) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2))
      simp only [B,cutSum]
      split_ifs <;> first | assumption | simp
    obtain ⟨hm',hi,hj,he,hp',hz⟩ := cross_bounds B hb ha
    refine ⟨_,hm',hi,hj,he,hp',fun z => ?_⟩
    rw [hz,sub_zero]
    exact crossSum_step I x i z
  exact mul_le_mul_of_nonneg_right
    (add_le_add_right (mul_le_mul_of_nonneg_right ht' hp) _) (by positivity)
end CausalEraseGatesRaiseLinearAttentionRecall
