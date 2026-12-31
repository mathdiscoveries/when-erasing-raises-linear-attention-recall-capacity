/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.ProductMeasurable

/-!
# Error event for selected factors with random test data
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
variable {r d m n T : ℕ} {δ s η β a : ℝ}
    (M : Sample r d m → Matrix (Fin n) (Fin d) ℝ)
    (H : Sample r d m → Matrix (Fin d) (Fin d) ℝ)
    (z : Sample r d m → Direction d) (l : List (Fin m))
    (hm : Measurable M) (hh : Measurable H) (hz : Measurable z)
    (hH : ∀ x, (H x).IsHermitian) (hf : ∀ x, √(((H x)ᵀ*H x).trace) ≤ η)
    (hu : η ≤ 1/2)
local notation "p₀" => (4*exp (-s/4) + (√2*exp (-s/4) + √2*exp (-s/4)))
local notation "kx" => (fun (x : Sample r d m) i => Prod.fst (x i))

include hm hh hz hH hf hu in
set_option maxHeartbeats 600000 in
theorem product_event (a β δ : ℝ) (T : ℕ) :
    let A := fun x => (1-β/d) • cfc (fun u : ℝ => (1-u)^((1:ℝ)/T)) (H x)
    let K := fun x => 1-A x
    let f := fun x (y : Direction d) =>
      (d:ℝ)*(d+2)/2*(y.val ⬝ᵥ (K x *ᵥ y.val)) - (d:ℝ)/2*(K x).trace
    let b := fun x y => if f x y ∈ Set.Icc (0:ℝ) 1 then f x y else 0
    let e := fun x => 4 * exp (-s/4) *
      (((d:ℝ)*(d+2)/2 + (d:ℝ)/2*√d)*√(((K x)ᵀ*K x).trace))
    let P := fun x => (l.map fun j =>
      1 - b x (kx x j) • vecMulVec (kx x j).val (kx x j).val).prod
    let D := fun x => M x*P x - M x*A x^l.length
    MeasurableSet {x |
      2*β*(δ*√(((M x)ᵀ*M x).trace))*(2*1) ≤ a/4 ∧
      (l.length:ℝ)*((2*β*(δ*√(((M x)ᵀ*M x).trace))*(2*1))^2 + p₀*(2*√(((M x)ᵀ*M x).trace))^2) ≤ (a/4)^2 ∧
      (l.length:ℝ)*((2*β*(δ*√(((M x)ᵀ*M x).trace))*(2*δ))^2 + p₀*(2*√(((M x)ᵀ*M x).trace))^2) ≤ (a*δ/4)^2 ∧
      (a*s + 2*T*√(((M x)ᵀ*M x).trace)*(d*e x) ≤ √(((D x)ᵀ*D x).trace) ∨
       a*δ*s + 2*T*√(((M x)ᵀ*M x).trace)*(d*e x) ≤ ‖(D x).toEuclideanLin (z x).val‖)} := by
  intro A K f b e P D
  have hA : Measurable A := product_root_measurable hh hH (fun x => (hf x).trans hu) β T
  have hK : Measurable K := measurable_const.sub hA
  have hP : Measurable P := product_list_measurable hK (k := fun x i => kx x i) (fun _ => by fun_prop) l
  have hD : Measurable D := (factor_mul_measurable hm hP).sub
    (factor_mul_measurable hm (product_power_measurable hA l.length))
  have hd := repair_eval_measurable hD hz
  have he : Measurable e := by
    have hc : Continuous fun N : Matrix (Fin d) (Fin d) ℝ => √((Nᵀ*N).trace) := by
      simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply]
      fun_prop
    exact measurable_const.mul (measurable_const.mul (hc.measurable.comp hK))
  have ht : Continuous fun N : Matrix (Fin n) (Fin d) ℝ => √((Nᵀ*N).trace) := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply]
    fun_prop
  have hn : Measurable fun x => √(((M x)ᵀ*M x).trace) := ht.measurable.comp hm
  have hn' : Measurable fun x => √(((D x)ᵀ*D x).trace) := ht.measurable.comp hD
  have h₀ := (measurable_const (a := 2*β)).mul ((measurable_const (a := δ)).mul hn)
  have h₁ := h₀.mul (measurable_const (a := (2:ℝ)*1))
  have h₂ := (measurable_const (a := p₀)).mul (((measurable_const (a := (2:ℝ))).mul hn).pow_const 2)
  have h₃ := h₀.mul (measurable_const (a := 2*δ))
  have h₄ := ((measurable_const (a := (2:ℝ)*T)).mul hn).mul ((measurable_const (a := (d:ℝ))).mul he)
  have h₅ : Measurable (fun _ : Sample r d m => (l.length:ℝ)) := measurable_const
  simp only [Set.ofPred_and,Set.ofPred_or]
  exact (measurableSet_le h₁ measurable_const).inter
    ((measurableSet_le (h₅.mul ((h₁.pow_const 2).add h₂)) measurable_const).inter
      ((measurableSet_le (h₅.mul ((h₃.pow_const 2).add h₂)) measurable_const).inter
        ((measurableSet_le (measurable_const.add h₄) hn').union
          (measurableSet_le (measurable_const.add h₄) hd.norm))))
end CausalEraseGatesRaiseLinearAttentionRecall
