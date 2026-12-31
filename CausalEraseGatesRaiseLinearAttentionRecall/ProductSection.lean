/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.ProductEvent

/-!
# Frozen design and tests for an adaptive erase epoch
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
local notation "k" => (fun (x : Sample r d m) i => Prod.fst (x i))

variable [NeZero d] [NeZero r]
include hm hh hz hH hf hu in
set_option maxHeartbeats 600000 in
/-- Ordered product estimates on the original sample. The design and test
data may use every value and all keys outside the selected list. -/
theorem product_section (hl : l.Nodup) (hq : l.length ≤ T)
    (hfix : ∀ x y, (∀ i ∉ l, (y i).1 = (x i).1) → (∀ i, (y i).2 = (x i).2) →
      H y = H x ∧ M y = M x ∧ z y = z x)
    (hT : 0 < T) (hs : 8 ≤ s) (hβ : β = s^2*d*(η/T)) (hb : 2*β ≤ 1)
    (hd : 0 < δ) (hsd : s ≤ d*δ^2) (ha : 0 < a) :
    let A := fun x => (1-β/d) • cfc (fun u : ℝ => (1-u)^((1:ℝ)/T)) (H x)
    let K := fun x => 1-A x
    let f := fun x (y : Direction d) =>
      (d:ℝ)*(d+2)/2*(y.val ⬝ᵥ (K x *ᵥ y.val)) - (d:ℝ)/2*(K x).trace
    let b := fun x y => if f x y ∈ Set.Icc (0:ℝ) 1 then f x y else 0
    let e := fun x => 4 * exp (-s/4) *
      (((d:ℝ)*(d+2)/2 + (d:ℝ)/2*√d)*√(((K x)ᵀ*K x).trace))
    let P := fun x => (l.map fun j =>
      1 - b x (k x j) • vecMulVec (k x j).val (k x j).val).prod
    let D := fun x => M x*P x - M x*A x^l.length
    (sampleLaw r d m).real {x |
      2*β*(δ*√(((M x)ᵀ*M x).trace))*(2*1) ≤ a/4 ∧
      (l.length:ℝ)*((2*β*(δ*√(((M x)ᵀ*M x).trace))*(2*1))^2 + p₀*(2*√(((M x)ᵀ*M x).trace))^2) ≤ (a/4)^2 ∧
      (l.length:ℝ)*((2*β*(δ*√(((M x)ᵀ*M x).trace))*(2*δ))^2 + p₀*(2*√(((M x)ᵀ*M x).trace))^2) ≤ (a*δ/4)^2 ∧
      (a*s + 2*T*√(((M x)ᵀ*M x).trace)*(d*e x) ≤ √(((D x)ᵀ*D x).trace) ∨
       a*δ*s + 2*T*√(((M x)ᵀ*M x).trace)*(d*e x) ≤ ‖(D x).toEuclideanLin (z x).val‖)} ≤
      2*((exp (1-s) + l.length*p₀)*exp (5/16)) := by
  let _ := spherical_probability d
  intro A K f b e P D
  refine key_section l.toFinset (product_event M H z l hm hh hz hH hf hu (s := s) a β δ T)
    (by positivity) ?_
  intro x
  let w : (Fin m → Direction d) → Sample r d m :=
    fun u i => (if i ∈ l.toFinset then u i else (x i).1, (x i).2)
  have he (u) := hfix x (w u) (fun i hi => by simp [w,hi]) (fun _ => rfl)
  have hM (u) := (he u).2.1
  have hZ (u) := (he u).2.2
  have hA (u) : A (w u) = A x := by simp only [A,(he u).1]
  have hE (u) : e (w u) = e x := by simp only [e,K,hA]
  have hP (u) : P (w u) =
      (l.map fun j => 1 - b x (u j) • vecMulVec (u j).val (u j).val).prod := by
    unfold P
    congr 1
    apply List.map_congr_left
    intro i hi
    have hk : k (w u) i = u i := by simp [w,hi]
    simp only [hk,b,f,K,hA]
  change (Measure.pi fun _ : Fin m => spherical d).real {u |
      2*β*(δ*√(((M (w u))ᵀ*M (w u)).trace))*(2*1) ≤ a/4 ∧
      (l.length:ℝ)*((2*β*(δ*√(((M (w u))ᵀ*M (w u)).trace))*(2*1))^2 + p₀*(2*√(((M (w u))ᵀ*M (w u)).trace))^2) ≤ (a/4)^2 ∧
      (l.length:ℝ)*((2*β*(δ*√(((M (w u))ᵀ*M (w u)).trace))*(2*δ))^2 + p₀*(2*√(((M (w u))ᵀ*M (w u)).trace))^2) ≤ (a*δ/4)^2 ∧
      (a*s + 2*T*√(((M (w u))ᵀ*M (w u)).trace)*(d*e (w u)) ≤ √(((D (w u))ᵀ*D (w u)).trace) ∨
       a*δ*s + 2*T*√(((M (w u))ᵀ*M (w u)).trace)*(d*e (w u)) ≤ ‖(D (w u)).toEuclideanLin (z (w u)).val‖)} ≤ _
  simp only [D,hM,hZ,hA,hP,hE]
  by_cases h₀ : 2*β*(δ*√(((M x)ᵀ*M x).trace))*(2*1) ≤ a/4
  · by_cases h₁ : (l.length:ℝ)*((2*β*(δ*√(((M x)ᵀ*M x).trace))*(2*1))^2 +
          p₀*(2*√(((M x)ᵀ*M x).trace))^2) ≤ (a/4)^2
    · by_cases h₂ : (l.length:ℝ)*((2*β*(δ*√(((M x)ᵀ*M x).trace))*(2*δ))^2 +
            p₀*(2*√(((M x)ᵀ*M x).trace))^2) ≤ (a*δ/4)^2
      · simp only [h₀,h₁,h₂,true_and]
        rw [← frobenius_trace] at h₀ h₁ h₂
        have h := product_finite (M x) (z x) l hl hq (hH x) (hf x) hu hT hs hβ hb
          hd hsd ha h₀ h₁ h₂
        simp only [frobenius_trace] at h
        exact h
      simp only [h₂,false_and,and_false,Set.ofPred_false,measureReal_empty]
      positivity
    simp only [h₁,false_and,and_false,Set.ofPred_false,measureReal_empty]
    positivity
  simp only [h₀,false_and,Set.ofPred_false,measureReal_empty]
  positivity
end CausalEraseGatesRaiseLinearAttentionRecall
