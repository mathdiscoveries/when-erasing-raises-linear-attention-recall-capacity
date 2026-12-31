/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.LaterFinite
public import CausalEraseGatesRaiseLinearAttentionRecall.ListOperatorBudget
public import CausalEraseGatesRaiseLinearAttentionRecall.ListFailure

/-!
# Logarithmic tests for the later corrections
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d m D : ℕ} [NeZero r] [NeZero d]
    (I J : Finset (Fin m)) (S : Sample r d m → Matrix (Fin r) (Fin d) ℝ)
    (hm : Measurable S)
    (hf : ∀ x y, (∀ i, i ∉ J → x i = y i) → S x = S y)
    (hd : Disjoint I J)
    {C E τ g : ℝ}
local notation "W" => (fun (x : Sample r d m) i => Matrix.toEuclideanLin (S x)
  (Subtype.val (Prod.fst (x i))))
local notation "V" => (fun (x : Sample r d m) j => Subtype.val (Prod.snd (x j)))
local notation "K" => (fun (x : Sample r d m) j => Subtype.val (Prod.fst (x j)))
local notation "L" => (fun (x : Sample r d m) (i : J) =>
  dangerList D I (W x) C τ (Prod.snd (x (Subtype.val i))))
local notation "G" => (fun (x : Sample r d m) => repairBatch J (fun _ => I) C τ S D x)
local notation "Y" => (fun (x : Sample r d m) => (2:ℝ) • (G x))

include hm hf hd in
set_option maxHeartbeats 1100000 in
/-- Logarithmic estimates for (3.9). S is fixed before the batch J and the
signal is expressed directly in terms of the score test on I × J. -/
theorem later_specialized (hD : 0 < D) (ht : 0 < τ) (hg : 0 ≤ g) (ho : 0 ≤ E)
    (hcap : 2*(C + D*E)*g ≤ r*τ^2) {q : ℝ} (hcost : (J.card:ℝ)*exp (-g) ≤ q)
    {N H s L₀ u : ℝ} (hn : (m:ℝ)*q ≤ N)
    (hu : 1 ≤ u) (hd' : 10000000*u ≤ log d) (hr : 10000000*u ≤ log r)
    (he : L₀ = log r+log d) (hm' : 0 < m) (hm'' : log m ≤ L₀)
    (hs : 10000*L₀ ≤ s) (hs' : log s ≤ u)
    (hn' : 0 < N) (hN : log (1+N) ≤ L₀-990000*u) (hD' : log D ≤ u)
    (hq : 0 < q) (hq' : log q ≤ -990000*u) (hH : 0 < H) (hH' : log H ≤ log r+10*u)
    (hg' : 10*L₀ ≤ D*(g-L₀)) :
    let a := exp (log (1+N)/2+2000*u)
    let b := exp (log d/2-300000*u)
    let c := exp (max (log d) (log r)/2-299000*u)
    let e := exp (log r/2-300000*u)
    let f := exp (-300000*u)
    let A := √(s/d)
    let R := √(s/r)
    (sampleLaw r d m).real {x | ¬ (
      (∀ i ∈ I, ‖W x i‖^2 ≤ C) →
      (∀ i ∈ I, ∀ p ∈ I, i ≠ p → |⟪W x i,W x p⟫_ℝ| ≤ E) →
      (∀ i j, i ≠ j → |⟪K x i,K x j⟫_ℝ| ≤ A) →
      (∀ l, ∀ i ∈ J, |⟪V x l,V x i⟫_ℝ - (if i = l then 1 else 0)| ≤ R) →
      ‖∑ j ∈ I, vecMulVec (K x j).ofLp (K x j).ofLp‖ ≤ H →
          √(((Y x)ᵀ * Y x).trace) ≤ 2*(a*s) ∧ ‖Y x‖ ≤ 2*(c*s) ∧
    (∀ l, ‖((Y x)ᵀ).toEuclideanLin (V x l)‖ ≤ 2*(b*s+2*D)) ∧
    (∀ p, ‖(Y x).toEuclideanLin (K x p)‖ ≤ 2*(e*s+q+D)) ∧
    (∀ p l, |⟪V x l,(Y x).toEuclideanLin (K x p)⟫_ℝ -
      2*(if l ∈ J ∧ p ∈ I ∧ τ ≤ ⟪W x p,V x l⟫_ℝ then 1 else 0)| ≤ 2*(f*s+2*(D*A)+q+D*R)))} ≤ exp (-5*L₀) := by
  intro a b c e f A R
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
  refine (later_finite I J S hm hf hd hD ht hg ho hcap hcost hn
    (exp_pos _) hk.1.le hv.1.le hq.le (exp_pos _) (exp_pos _) (exp_pos _) (exp_pos _)
    h1 h2 h3 h4 h5 (h4.trans h6) h7 h8 h9 h10 h11 s).trans ?_
  exact later_failure_budget hL (by positivity) hm'' hg' (by positivity)
    (list_failure_budget hL hs (by positivity) hm'' (by positivity) (by linarith)
      (by positivity) (by linarith) (by positivity) (by linarith [hv.2.2.2]))
end CausalEraseGatesRaiseLinearAttentionRecall
