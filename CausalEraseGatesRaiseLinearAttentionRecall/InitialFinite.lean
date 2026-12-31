/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.InitialBatches

/-!
# Finite probability estimate for the first repair matrix
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d m B D : ℕ} (main : Finset (Fin m)) (block : Fin m → Fin B)
    (C τ δ : ℝ)
local notation "J" => (fun a => Finset.filter (fun j => block j = a) main)
local notation "F" => (fun a b => Finset.filter (fun j => block j ∉ (insert a (singleton b : Finset (Fin B)))) main)

variable [NeZero r] [NeZero d]
local notation "M" => (fun (x : Sample r d m) a b => writesOn (F a b) x)
local notation "K" => (fun (x : Sample r d m) i => Subtype.val (Prod.fst (x i)))
local notation "V" => (fun (x : Sample r d m) i => Subtype.val (Prod.snd (x i)))
local notation "W" => (fun (x : Sample r d m) a b i => Matrix.toEuclideanLin (M x a b) (K x i))
local notation "S" => (fun (x : Sample r d m) i j => V x j ⬝ᵥ (M x (block i) (block j) *ᵥ K x i))
local notation "G" => (fun (x : Sample r d m) => initialCorrection main block C τ δ D x)

/-- Finite form of the five conclusions of Lemma 3.3 on the main-phase
good event. Its hypotheses inside the probability can be supplied separately. -/
theorem initial_finite (hD : 1 ≤ D)
    {g g' q : ℝ} (ht : 0 < τ) (hg : 0 ≤ g) (htc : 2*C*g ≤ r*τ^2)
    (hδ : 0 < δ) (hg' : 0 ≤ g') (hδc : 2*C*g' ≤ r*δ^2)
    (hτ : (m:ℝ)*exp (-g) ≤ q) (how : exp (-g') ≤ q)
    {N a A R H b c e f : ℝ} (hn : (m:ℝ)*q ≤ N)
    (hp : 0 < a) (ha : 0 ≤ A) (hR : 0 ≤ R) (hq : 0 ≤ q)
    (hb : 0 < b) (hc : 0 < c) (he : 0 < e) (hF : 0 < f)
    (h1 : (D:ℝ) ≤ a/4) (h2 : N*(D:ℝ)^2 ≤ (a/4)^2)
    (h3 : R * D ≤ b/4)
    (h4 : N * (R * D)^2 + (m:ℝ) * (2 * exp (-(r:ℝ)*R^2/2) * (D:ℝ)^2) ≤ (b/4)^2)
    (h5 : (D:ℝ) ≤ c/128)
    (h6 : N * (R * D)^2 + (m:ℝ) * (2 * exp (-(r:ℝ)*R^2/2) * (D:ℝ)^2) ≤ c^2/48)
    (h7 : D*(q*H) ≤ c^2/48)
    (h8 : D*A ≤ e/4) (h9 : N*(D*A)^2 ≤ (e/4)^2)
    (h10 : R * (D*A) ≤ f/4)
    (h11 : N * (R * (D*A))^2 + (m:ℝ) * (2 * exp (-(r:ℝ)*R^2/2) * (D*A)^2) ≤
      (f/4)^2) (s : ℝ) :
    let p₀ := exp (1-s) * exp (5/16)
    let p₁ := (exp (1-s) + (m:ℝ) * (2 * exp (-(r:ℝ)*R^2/2))) * exp (5/16)
    let P := p₀ + (4 * (r + d : ℝ) * exp (-s) + (m*p₁ + (m*p₀ + m*(m*p₁))))
    let T := 2*((B:ℝ)^2+B)
    (sampleLaw r d m).real {x | ¬ (
      (∀ i ∈ main, ((main.erase i).filter fun j => τ ≤ S x i j).card < D) →
      (∀ i ∈ main, ((main.erase i).filter fun j => τ ≤ S x j i).card < D) →
      (∀ i ∈ main, ∀ j ∈ main, ‖W x (block i) (block j) i‖ ^ 2 ≤ C) →
      ‖∑ j ∈ main, vecMulVec (K x j).ofLp (K x j).ofLp‖ ≤ H →
      (∀ p ∈ main, ∀ j, p ≠ j → |⟪K x p,K x j⟫_ℝ| ≤ A) →
      (∀ l ∈ main, ∀ i ∈ main, |⟪V x l,V x i⟫_ℝ - (if i = l then 1 else 0)| ≤ R) →
      √(((G x)ᵀ * G x).trace) ≤ T*(a*s) ∧ ‖G x‖ ≤ T*(c*s) ∧
      (∀ l, ‖((G x)ᵀ).toEuclideanLin (V x l)‖ ≤ T*(b*s+2*D)) ∧
      (∀ p ∈ main, ‖(G x).toEuclideanLin (K x p)‖ ≤ T*(e*s+q+D)) ∧
      (∀ p ∈ main, ∀ l ∈ main,
        |⟪V x l,(G x).toEuclideanLin (K x p)⟫_ℝ -
          (2*(if p ≠ l ∧ τ ≤ S x p l then 1 else 0) -
            2*(if p = l ∧ S x p l ≤ -δ then 1 else 0))| ≤ T*(f*s+2*(D*A)+q+D*R)))} ≤
      B*(B*P) + B*P := by
  let _ := sampleLaw_probability r d m
  apply le_trans _ (initial_batches main block C τ δ ht hg htc hδ hg' hδc hτ how hn hp ha hR
    hq hb hc he hF h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 s)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx hh
  exact hx fun hr hc' he' => initial_bound main block C τ δ x hD hr hc' he' hh.1 hh.2

end CausalEraseGatesRaiseLinearAttentionRecall
