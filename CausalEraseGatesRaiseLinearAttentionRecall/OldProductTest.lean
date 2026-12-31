/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.RowFactor

/-!
# Single old query and arbitrary competitor after one erase product
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d m T : ℕ} [NeZero d] [NeZero r] {δ s η β a U : ℝ}
    (S : Sample r d m → Matrix (Fin r) (Fin d) ℝ)
    (H : Sample r d m → Matrix (Fin d) (Fin d) ℝ)
    (l : List (Fin m))
    (hm : Measurable S) (hh : Measurable H)
    (hH : ∀ x, (H x).IsHermitian) (hf : ∀ x, √(((H x)ᵀ*H x).trace) ≤ η)
    (hu : η ≤ 1/2) (hl : l.Nodup) (hq : l.length = T)
    (hfix : ∀ x y, (∀ i ∉ l, y i = x i) → H y = H x ∧ S y = S x)
    (hT : 0 < T) (hs : 8 ≤ s) (hβ : β = s^2*d*(η/T)) (hb : 2*β ≤ 1)
    (hd : 0 < δ) (hsd : s ≤ d*δ^2) (ha : 0 < a)
local notation "p₀" => (4*exp (-s/4) + (√2*exp (-s/4) + √2*exp (-s/4)))
local notation "k" => (fun (x : Sample r d m) i => Prod.fst (x i))
local notation "v" => (fun (x : Sample r d m) j => Prod.snd (x j))
local notation "C" => (4 * exp (-s/4) *
  (((d:ℝ)*(d+2)/2 + (d:ℝ)/2*√d)*(3*√d)))

include hm hh hH hf hu hl hq hfix hT hs hβ hb hd hsd ha in
set_option maxHeartbeats 800000 in
/-- For an old query the signed correction must be retained, even for
a fresh competitor. Only the query key is required to be outside the batch. -/
theorem old_product_test (i j : Fin m) (hi : i ∉ l)
    (h₀ : 2*β*(δ*U)*(2*1) ≤ a/4)
    (h₁ : (T:ℝ)*((2*β*(δ*U)*(2*1))^2 + p₀*(2*U)^2) ≤ (a/4)^2)
    (h₂ : (T:ℝ)*((2*β*(δ*U)*(2*δ))^2 + p₀*(2*U)^2) ≤ (a*δ/4)^2) :
    let A := fun x => (1-β/d) • cfc (fun u : ℝ => (1-u)^((1:ℝ)/T)) (H x)
    let K := fun x => 1-A x
    let f := fun x (y : Direction d) =>
      (d:ℝ)*(d+2)/2*(y.val ⬝ᵥ (K x *ᵥ y.val)) - (d:ℝ)/2*(K x).trace
    let b := fun x y => if f x y ∈ Set.Icc (0:ℝ) 1 then f x y else 0
    let P := fun x => (l.map fun t =>
      1 - b x (k x t) • vecMulVec (k x t).val (k x t).val).prod
    let score := fun x (M : Matrix (Fin r) (Fin d) ℝ) i j =>
      ⟪(v x j).val,M.toEuclideanLin (k x i).val⟫_ℝ
    (sampleLaw r d m).real {x | ¬ (‖((S x)ᵀ).toEuclideanLin (v x j).val‖ ≤ U →
      |score x (S x*P x) i j - (1-β/d)^T*(score x (S x) i j - score x (S x*H x) i j)| <
        a*δ*s + 2*T*U*(d*C))} ≤
      2*((exp (1-s) + T*p₀)*exp (5/16)) := by
  let _ := sampleLaw_probability r d m
  intro A K f b P score
  let u := fun x => ((S x)ᵀ).toEuclideanLin (v x j).val
  let M := fun x => replicateRow (Fin 1) (u x).ofLp
  let z := fun x => k x i
  have hm' : Measurable M := by
    have h : Measurable u := repair_eval_measurable (transpose_measurable hm)
      (show Measurable fun x => v x j by fun_prop)
    refine Measurable.of_eval_matrix _ fun _ t => ?_
    change Measurable fun x => u x t
    fun_prop
  have hfixed (x y : Sample r d m) (hk : ∀ t ∉ l, (y t).1 = (x t).1)
      (hv : ∀ t, (y t).2 = (x t).2) : H y = H x ∧ M y = M x ∧ z y = z x := by
    have ht := hfix x y (fun t ht => Prod.ext (hk t ht) (hv t))
    exact ⟨ht.1,by simp only [M,u,ht.2,hv],hk i hi⟩
  have ht := product_section M H z l hm' hh (by unfold z; fun_prop) hH hf hu hl hq.le
    hfixed hT hs hβ hb hd hsd ha
  rw [hq] at ht
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ht
  intro x hx
  rw [Set.mem_ofPred_eq] at hx ⊢
  push Not at hx
  have hη := (Real.sqrt_nonneg _).trans (hf x)
  have hbn : 0 ≤ β := by rw [hβ]; positivity
  have hbi : β ∈ Set.Icc (0:ℝ) 1 := ⟨hbn,by linarith⟩
  have hn : √(((M x)ᵀ*M x).trace) ≤ U := (test_row_norm (u x)).trans_le hx.1
  have hU := (Real.sqrt_nonneg _).trans hn
  have hc : √(((K x)ᵀ * K x).trace) ≤ 3*√d := factor_cost_norm (hH x) ((hf x).trans hu) hbi hT
  refine ⟨le_trans ?_ h₀,le_trans ?_ h₁,le_trans ?_ h₂,Or.inr ?_⟩
  · gcongr
  · gcongr
  · gcongr
  have heq : A x ^ T = (1-β/d)^T • (1-H x) := full_power (hH x) ((hf x).trans hu) _ hT
  refine le_trans ?_ (hx.2.trans ?_)
  · gcongr
    dsimp only
    gcongr
  · change _ ≤ ‖(M x*P x-M x*A x^T).toEuclideanLin (z x).val‖
    rw [heq]
    exact test_row_error (S x) (P x) (H x) (v x j) (k x i) _
end CausalEraseGatesRaiseLinearAttentionRecall
