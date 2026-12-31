/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.LaterBound

/-!
# Finite probability bound for a subsequent write repair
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
/-- Finite estimates for (3.9). S is fixed before the batch J and the
signal is expressed directly in terms of the score test on I × J. -/
theorem later_finite (hD : 0 < D) (ht : 0 < τ) (hg : 0 ≤ g) (ho : 0 ≤ E)
    (hcap : 2*(C + D*E)*g ≤ r*τ^2) {q : ℝ} (hcost : (J.card:ℝ)*exp (-g) ≤ q)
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
      2*(if l ∈ J ∧ p ∈ I ∧ τ ≤ ⟪W x p,V x l⟫_ℝ then 1 else 0)| ≤ 2*(f*s+2*(D*A)+q+D*R)))} ≤
      (m:ℝ)*((m:ℝ)^D*(exp (-g)^D + exp (-g)^D)) + P := by
  let _ := sampleLaw_probability r d m
  have h₁ : 2*C*g ≤ r*τ^2 := by
    refine le_trans ?_ hcap
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  have hf' (z z' : Sample r d m) (hk : ∀ i, (z' i).1 = (z i).1)
      (hv : ∀ i ∉ J, (z' i).2 = (z i).2) : S z' = S z :=
    hf z' z fun i hi => Prod.ext (hk i) (hv i hi)
  have hcost' (j : Fin m) :
      ((Finset.univ.filter fun _ : J => j ∈ I).card:ℝ) * exp (-g) ≤ q := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le) hcost
    norm_cast
    exact (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_univ,Fintype.card_coe])
  have h := uniform_batch J (fun _ => I) S hm hf' I (fun _ => Finset.Subset.refl I)
    ht hg h₁ hcost' hn hp ha hR hq hb hc he hF h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 s D
  dsimp only at h
  have hu := failure_pair (later_short I J S hm hf hd hD ht hg ho hcap) h
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hu
  intro x hx hh
  apply hx
  intro hE hO
  obtain ⟨hr,hl⟩ := hh.1 hE hO
  exact later_bound I J S x hh.2 hE hr hl

end CausalEraseGatesRaiseLinearAttentionRecall
