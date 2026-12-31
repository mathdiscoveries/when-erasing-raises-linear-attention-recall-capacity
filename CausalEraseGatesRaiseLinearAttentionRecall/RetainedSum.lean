/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.CrossBounds

/-!
# The retained prefix of the main phase
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
variable {r d m : ℕ}

theorem before_insert (I : Finset (Fin m)) (i : Fin m) :
    I.filter (fun j => j.val < i.val+1) =
      if i ∈ I then insert i (I.filter (fun j => j.val < i.val))
      else I.filter (fun j => j.val < i.val) := by
  ext j
  by_cases e : j = i
  · subst j
    split <;> simp_all
  have h : j.val ≠ i.val := fun h => e (Fin.ext h)
  have he : j.val < i.val+1 ↔ j.val < i.val := by omega
  split <;> simp only [Finset.mem_filter,Finset.mem_insert,he,e,false_or]

/-- Refresh an increment without altering earlier increments or their parameters. -/
theorem refresh_prefix {α E : Type} [AddCommMonoid E] (I : Finset (Fin m))
    (Y : Fin m → (Fin m → α) → E)
    (hy : ∀ j x y, (∀ i : Fin m, i.val ≤ j.val → x i = y i) → Y j x = Y j y)
    (x : Fin m → α) (i : Fin m) (z : α) :
    (∑ j ∈ I.filter (fun j => j.val < i.val+1), Y j (Function.update x i z)) =
    (∑ j ∈ I.filter (fun j => j.val < i.val), Y j x) +
      if i ∈ I then Y i (Function.update x i z) else 0 := by
  have he : (∑ j ∈ I.filter (fun j => j.val < i.val), Y j (Function.update x i z)) =
      ∑ j ∈ I.filter (fun j => j.val < i.val), Y j x := by
    apply Finset.sum_congr rfl
    intro j hj
    apply hy
    intro k hk
    exact Function.update_of_ne (show k ≠ i from fun e => by
      subst k
      exact (not_lt.mpr hk) (Finset.mem_filter.mp hj).2) _ _
  rw [before_insert]
  split
  · rw [Finset.sum_insert (by simp),he,add_comm]
  rw [he,add_zero]

/-- Partial sum of the retained unit writes, at the start of step t. -/
@[expose] noncomputable def retainedSum (I : Finset (Fin m)) (t : ℕ) (x : Sample r d m) :=
  ∑ i ∈ I.filter (fun j => j.val < t), vecMulVec (x i).2.val (x i).1.val

/-- Coefficient matrix for the stopped cross term of Lemma 3.2. -/
@[expose] noncomputable def cutSum (I : Finset (Fin m)) (t : ℕ) (x : Sample r d m) :=
  let B := retainedSum I t x
  if (Bᵀ*B).trace ≤ 2*(m:ℝ) then B else 0

theorem cutSum_prefix (I : Finset (Fin m)) (t : ℕ) (x y : Sample r d m)
    (h : ∀ i : Fin m, i.val < t → x i = y i) :
    cutSum I t x = cutSum I t y := by
  have he : retainedSum I t x = retainedSum I t y := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [h i (Finset.mem_filter.mp hi).2]
  simp only [cutSum,he]

theorem cutSum_measurable (I : Finset (Fin m)) (t : ℕ) :
    Measurable (cutSum (r := r) (d := d) I t) := by
  have hc : Continuous (retainedSum (r := r) (d := d) I t) :=
    continuous_finsetSum _ fun i _ => rank_continuous.comp (continuous_apply i)
  have ht : Continuous (fun x : Sample r d m =>
      ((retainedSum I t x)ᵀ * retainedSum I t x).trace) := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply]
    fun_prop
  exact Measurable.ite (measurableSet_le ht.measurable measurable_const)
    hc.measurable measurable_const
end CausalEraseGatesRaiseLinearAttentionRecall
