/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.InitialFinite
public import CausalEraseGatesRaiseLinearAttentionRecall.ListOperatorBudget
public import CausalEraseGatesRaiseLinearAttentionRecall.ListFailure

/-!
# Logarithmic tests for the initial corrections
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

set_option maxHeartbeats 1100000 in
/-- Logarithmic form of the five conclusions of Lemma 3.3 on the main-phase
good event. Its hypotheses inside the probability can be supplied separately. -/
theorem initial_specialized (hD : 1 ≤ D)
    {g g' q : ℝ} (ht : 0 < τ) (hg : 0 ≤ g) (htc : 2*C*g ≤ r*τ^2)
    (hδ : 0 < δ) (hg' : 0 ≤ g') (hδc : 2*C*g' ≤ r*δ^2)
    (hτ : (m:ℝ)*exp (-g) ≤ q) (how : exp (-g') ≤ q)
    {N H s L₀ u : ℝ} (hn : (m:ℝ)*q ≤ N)
    (hu : 1 ≤ u) (hd' : 10000000*u ≤ log d) (hr : 10000000*u ≤ log r)
    (he : L₀ = log r+log d) (hm' : 0 < m) (hm'' : log m ≤ L₀)
    (hs : 10000*L₀ ≤ s) (hs' : log s ≤ u)
    (hn' : 0 < N) (hN : log (1+N) ≤ L₀-990000*u) (hD' : log D ≤ u)
    (hq : 0 < q) (hq' : log q ≤ -990000*u) (hH : 0 < H) (hH' : log H ≤ log r+10*u)
    (hB : 0 < B) (hB' : log B ≤ L₀) :
    let a := exp (log (1+N)/2+2000*u)
    let b := exp (log d/2-300000*u)
    let c := exp (max (log d) (log r)/2-299000*u)
    let e := exp (log r/2-300000*u)
    let f := exp (-300000*u)
    let A := √(s/d)
    let R := √(s/r)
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
            2*(if p = l ∧ S x p l ≤ -δ then 1 else 0))| ≤ T*(f*s+2*(D*A)+q+D*R)))} ≤ exp (-50*L₀) := by
  intro a b c e f A R T
  have dpos := NeZero.pos d
  have rpos := NeZero.pos r
  have d₀ : 0 < D := hD
  have hL : 1 ≤ L₀ := by linarith
  have hs₀ : 0 < s := by linarith
  have hk := projection_budget (d := (d:ℝ)) (by positivity) hs₀ hs' hL hs
  have hv := projection_budget (d := (r:ℝ)) (by positivity) hs₀ hs' hL hs
  obtain ⟨⟨h1,h2⟩,h8,h9⟩ := list_norm_budget (r := (r:ℝ)) (d := (d:ℝ)) hu hn'
    (by positivity) hD' hk.1 hk.2.1 (by linarith)
  obtain ⟨⟨h3,h4⟩,h10,h11⟩ := list_score_budget hu hd' hr he (by positivity) hm''
    hn' hN (by positivity) hD' hk.1 hk.2.1 hv.1 hv.2.1 hv.2.2.2
  obtain ⟨h5,h6,h7⟩ := list_operator_budget (r := (r:ℝ)) hu hd' (by positivity) hD'
    hq hq' hH hH'
  refine (initial_finite main block C τ δ hD ht hg htc hδ hg' hδc hτ how hn
    (exp_pos _) hk.1.le hv.1.le hq.le (exp_pos _) (exp_pos _) (exp_pos _) (exp_pos _)
    h1 h2 h3 h4 h5 (h4.trans h6) h7 h8 h9 h10 h11 s).trans ?_
  exact initial_failure_budget hL (by positivity) hB' (by positivity)
    (list_failure_budget hL hs (by positivity) hm'' (by positivity) (by linarith)
      (by positivity) (by linarith) (by positivity) (by linarith [hv.2.2.2]))
end CausalEraseGatesRaiseLinearAttentionRecall
