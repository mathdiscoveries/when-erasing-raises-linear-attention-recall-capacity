/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.NormBounds
public import CausalEraseGatesRaiseLinearAttentionRecall.SparseFrobenius

/-!
# Measurable prefixes and conditional centering of a product expansion
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
variable {ι α : Type} [MeasurableSpace α] {r d : ℕ}

theorem factor_mul_measurable {f : α → Matrix (Fin r) (Fin d) ℝ}
    {g : α → Matrix (Fin d) (Fin d) ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => f x * g x) := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  simp only [mul_apply]
  exact Finset.measurable_fun_sum _ fun k _ => hf.eval_matrix.mul hg.eval_matrix

theorem factor_prefix_measurable (M : Matrix (Fin r) (Fin d) ℝ)
    {Y : α → Matrix (Fin d) (Fin d) ℝ} (hm : Measurable Y) (l : List ι) :
    Measurable (fun x : ι → α => M*(l.map fun j => 1 - Y (x j)).prod) := by
  have h : Measurable (fun x : ι → α => (l.map fun j => 1 - Y (x j)).prod) := by
    induction l with
    | nil => exact measurable_const
    | cons i l ih =>
      simp only [List.map_cons,List.prod_cons]
      refine factor_mul_measurable ?_ ih
      exact measurable_const.sub (hm.comp (show Measurable (fun x : ι → α => x i) by fun_prop))
  exact factor_mul_measurable measurable_const h

omit [MeasurableSpace α] in
theorem factor_prefix_local (M : Matrix (Fin r) (Fin d) ℝ)
    (Y : α → Matrix (Fin d) (Fin d) ℝ) (l : List ι) (i : Fin l.length) (x y : ι → α)
    (h : ∀ j : Fin l.length, j < i → x (l.get j) = y (l.get j)) :
    M*((l.take i.val).map fun j => 1 - Y (x j)).prod =
    M*((l.take i.val).map fun j => 1 - Y (y j)).prod := by
  have he : ∀ j ∈ l.take i.val, x j = y j := by
    intro j hj
    obtain ⟨n,hn,rfl⟩ := List.mem_iff_getElem.mp hj
    rw [List.getElem_take]
    rw [List.length_take] at hn
    exact h ⟨n,(lt_min_iff.mp hn).2⟩ (lt_min_iff.mp hn).1
  rw [List.map_congr_left (g := fun j => 1 - Y (y j)) (fun j hj => by rw [he j hj])]

/-- Fix the prefix and the deterministic suffix when taking the mean of
one driving matrix in (3.12). -/
theorem factor_center {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : Matrix (Fin r) (Fin d) ℝ →L[ℝ] E)
    (N : Matrix (Fin r) (Fin d) ℝ) (C : Matrix (Fin d) (Fin d) ℝ)
    {μ : Measure α} {Y : α → Matrix (Fin d) (Fin d) ℝ} (hi : Integrable Y μ) (t : α) :
    F (N * (Y t - ∫ z, Y z ∂μ) * C) =
      F (N * Y t * C) - ∫ z, F (N * Y z * C) ∂μ := by
  let L : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin r) (Fin d) ℝ :=
    { toFun := fun A => N*A*C
      map_add' := by intro A B; rw [Matrix.mul_add,Matrix.add_mul]
      map_smul' := by intro a A; rw [Matrix.mul_smul,Matrix.smul_mul]; rfl }
  have hh := (F.comp L.toContinuousLinearMap).integral_comp_comm hi
  rw [Matrix.mul_sub,Matrix.sub_mul,map_sub]
  exact congrArg (fun u => F (N * Y t * C) - u) hh.symm
end CausalEraseGatesRaiseLinearAttentionRecall
