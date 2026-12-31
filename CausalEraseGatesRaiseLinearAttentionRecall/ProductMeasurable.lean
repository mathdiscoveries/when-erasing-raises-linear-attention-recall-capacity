/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.ProductFinite
public import CausalEraseGatesRaiseLinearAttentionRecall.RootMeasurable
public import CausalEraseGatesRaiseLinearAttentionRecall.BatchMeasurable
public import CausalEraseGatesRaiseLinearAttentionRecall.KeySection

/-!
# Measurability of random ordered products and their deterministic approximations
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
variable {Ω ι : Type} [MeasurableSpace Ω] {d r : ℕ}

theorem product_root_measurable {H : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hm : Measurable H) (hH : ∀ x, (H x).IsHermitian)
    (hf : ∀ x, √(((H x)ᵀ*H x).trace) ≤ 1/2) (β : ℝ) (T : ℕ) :
    Measurable (fun x => (1-β/d) • cfc (fun u : ℝ => (1-u)^((1:ℝ)/T)) (H x)) := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  simp only [Matrix.smul_apply,smul_eq_mul]
  exact measurable_const.mul (root_measurable (H := H) (fun _ _ => hm.eval_matrix) hH hf _ i j)

theorem product_list_measurable {K : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hm : Measurable K) {k : Ω → ι → Direction d}
    (hk : ∀ i, Measurable fun x => k x i) (l : List ι) :
    let f := fun x i => (d:ℝ)*(d+2)/2*((k x i).val ⬝ᵥ (K x *ᵥ (k x i).val)) -
      (d:ℝ)/2*(K x).trace
    let b := fun x i => if f x i ∈ Set.Icc (0:ℝ) 1 then f x i else 0
    Measurable fun x => (l.map fun i =>
      1 - b x i • vecMulVec (k x i).val (k x i).val).prod := by
  intro f b
  have hb (i) : Measurable fun x => b x i := by
    have h : Measurable fun x => f x i := by
      have he (j l) : Measurable fun x => K x j l := hm.eval_matrix
      have hi := hk i
      simp only [f,dotProduct,mulVec,trace,diag_apply]
      fun_prop
    exact Measurable.ite (h measurableSet_Icc) h measurable_const
  induction l with
  | nil => exact measurable_const
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons]
    refine factor_mul_measurable (measurable_const.sub ((hb i).smul ?_)) ih
    refine Measurable.of_eval_matrix _ fun j l => ?_
    simp only [vecMulVec_apply]
    have hi := hk i
    fun_prop

theorem product_power_measurable {H : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hm : Measurable H) (n : ℕ) : Measurable fun x => H x ^ n := by
  induction n with
  | zero => simp only [pow_zero]; exact measurable_const
  | succ n ih =>
    simp only [pow_succ]
    exact factor_mul_measurable ih hm
end CausalEraseGatesRaiseLinearAttentionRecall
