/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.OldProductTest

/-!
# Old-query scores across a batch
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
/-- Simultaneous comparison for every query outside the batch. -/
theorem old_product_all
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
    (sampleLaw r d m).real {x | ¬ ∀ i j, i ∉ l → (‖((S x)ᵀ).toEuclideanLin (v x j).val‖ ≤ U →
      |score x (S x*P x) i j - (1-β/d)^T*(score x (S x) i j - score x (S x*H x) i j)| <
        a*δ*s + 2*T*U*(d*C))} ≤
      m*(m*(2*((exp (1-s) + T*p₀)*exp (5/16)))) := by
  let _ := sampleLaw_probability r d m
  intro A K f b P score
  refine failure_all fun i => failure_all fun j => ?_
  by_cases hi : i ∈ l
  · have h : {x : Sample r d m | ¬ (i ∉ l → (‖((S x)ᵀ).toEuclideanLin (v x j).val‖ ≤ U →
      |score x (S x*P x) i j - (1-β/d)^T*(score x (S x) i j - score x (S x*H x) i j)| <
        a*δ*s + 2*T*U*(d*C)))} = ∅ := Set.eq_empty_of_forall_notMem fun _ h => h fun hn => (hn hi).elim
    rw [h,measureReal_empty]
    positivity
  have ht := old_product_test S H l hm hh hH hf hu hl hq hfix hT hs hβ hb hd hsd ha i j hi h₀ h₁ h₂
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ht
  exact fun _ hx h => hx (fun _ => h)
end CausalEraseGatesRaiseLinearAttentionRecall
