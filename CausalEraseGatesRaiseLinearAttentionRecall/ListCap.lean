/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.GroupCap
public import CausalEraseGatesRaiseLinearAttentionRecall.WritesOn

/-!
# Joint tail estimates in both directions of the danger graph
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace Matrix.Norms.L2Operator
variable {r d m : ℕ} [NeZero r] [NeZero d] {a b C : ℝ}

omit [NeZero r] [NeZero d] in
theorem score_inner (M : Matrix (Fin r) (Fin d) ℝ) (k : Direction d) (v : Direction r) :
    v.val ⬝ᵥ (M *ᵥ k.val) = ⟪M.toEuclideanLin k.val,v.val⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change _ = _ ⬝ᵥ star (M *ᵥ k.val)
  simp

/-- Fix one query and test all competing values outside the retained set. -/
theorem row_cap (I J : Finset (Fin m)) (i : Fin m) (hi : i ∉ J) (hj : Disjoint I J)
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 2*C*b ≤ (r:ℝ)*a^2) :
    (sampleLaw r d m).real {x |
      (∑ l, (writesOn I x *ᵥ (x i).1.val) l ^ 2) ≤ C ∧
      ∀ j ∈ J, a ≤ (x j).2.val ⬝ᵥ (writesOn I x *ᵥ (x i).1.val)} ≤
      exp (-b)^J.card := by
  let _ := spherical_probability r
  let _ := spherical_probability d
  let F (x : Sample r d m) := (writesOn I x).toEuclideanLin (x i).1.val
  have hm : Measurable F := by
    have h := writes_continuous (r := r) (d := d) I
    change Measurable fun x : Sample r d m =>
      (EuclideanSpace.equiv (Fin r) ℝ).symm (writesOn I x *ᵥ (x i).1.val)
    fun_prop
  have hf : ∀ x y, (∀ k, k ∉ J → x k = y k) → F x = F y := by
    intro x y e
    have he : writesOn I x = writesOn I y := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [e k (Finset.disjoint_left.mp hj hk)]
    unfold F
    rw [he,e i hi]
  simp only [readout_energy,score_inner]
  exact group_cap ((spherical d).prod (spherical r)) J
    (v := Prod.snd) measurePreserving_snd F hm hf ha hb hc

/-- Fix one competitor and test all queries outside the retained set. -/
theorem column_cap (I J : Finset (Fin m)) (i : Fin m) (hi : i ∉ J) (hj : Disjoint I J)
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 2*C*b ≤ (d:ℝ)*a^2) :
    (sampleLaw r d m).real {x |
      (∑ l, ((writesOn I x)ᵀ *ᵥ (x i).2.val) l ^ 2) ≤ C ∧
      ∀ j ∈ J, a ≤ (x i).2.val ⬝ᵥ (writesOn I x *ᵥ (x j).1.val)} ≤
      exp (-b)^J.card := by
  let _ := spherical_probability r
  let _ := spherical_probability d
  let F (x : Sample r d m) := ((writesOn I x)ᵀ).toEuclideanLin (x i).2.val
  have hm : Measurable F := by
    have h := writes_continuous (r := r) (d := d) I
    change Measurable fun x : Sample r d m =>
      (EuclideanSpace.equiv (Fin d) ℝ).symm ((writesOn I x)ᵀ *ᵥ (x i).2.val)
    fun_prop
  have hf : ∀ x y, (∀ k, k ∉ J → x k = y k) → F x = F y := by
    intro x y e
    have he : writesOn I x = writesOn I y := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [e k (Finset.disjoint_left.mp hj hk)]
    unfold F
    rw [he,e i hi]
  simp only [adjoint_energy,adjoint_score,← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    conjTranspose_eq_transpose_of_trivial]
  exact group_cap ((spherical d).prod (spherical r)) J
    (v := Prod.fst) measurePreserving_fst F hm hf ha hb hc
end CausalEraseGatesRaiseLinearAttentionRecall
