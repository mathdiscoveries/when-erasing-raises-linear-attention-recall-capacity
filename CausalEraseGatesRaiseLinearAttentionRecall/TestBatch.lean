/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.TestLists
public import CausalEraseGatesRaiseLinearAttentionRecall.BatchAll

/-!
# Simultaneous bounds for threshold lists
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d m D : ℕ} [NeZero r] (J : Finset (Fin m)) (E : J → Finset (Fin m))
    (S : Sample r d m → Matrix (Fin r) (Fin d) ℝ)
    (hS : Measurable S)
    (hf : ∀ z z' : Sample r d m, (∀ i, (z' i).1 = (z i).1) →
      (∀ i ∉ J, (z' i).2 = (z i).2) → S z' = S z)
local notation "K" => (fun (z : Sample r d m) i => Prod.fst (z i))
local notation "V" => (fun (z : Sample r d m) i => Prod.snd (z i))
local notation "B" => (fun (z : Sample r d m) (i : J) => Prod.snd (z (Subtype.val i)))
variable {U τ g q : ℝ}
local notation "W" => (fun (z : Sample r d m) j => Matrix.toEuclideanLin (S z)
  (Subtype.val (K z j)))
local notation "L" => (fun z (i : J) => dangerList D (E i) (W z) U τ)
local notation "G" => (fun z => listCorrection (K z) (L z) (B z))
variable [NeZero d]

include hS hf in
/-- Application to threshold lists, with a common upper bound on
the summed inclusion probabilities at each key. -/
theorem test_batch_all (I : Finset (Fin m)) (hI : ∀ i, E i ⊆ I)
    (ht : 0 < τ) (hg : 0 ≤ g) (hcap : 2*U*g ≤ r*τ^2)
    (hcost : ∀ j, ((Finset.univ.filter fun i => j ∈ E i).card:ℝ) * exp (-g) ≤ q)
    {N a A R C b c e f : ℝ} (hn : (m:ℝ)*q ≤ N)
    (hp : 0 < a) (ha : 0 ≤ A) (hR : 0 ≤ R) (hq : 0 ≤ q)
    (hb : 0 < b) (hc : 0 < c) (he : 0 < e) (hF : 0 < f)
    (h1 : (D:ℝ) ≤ a/4) (h2 : N*(D:ℝ)^2 ≤ (a/4)^2)
    (h3 : R * D ≤ b/4)
    (h4 : N * (R * D)^2 + Fintype.card J * (2 * exp (-(r:ℝ)*R^2/2) * (D:ℝ)^2) ≤ (b/4)^2)
    (h5 : (D:ℝ) ≤ c/128)
    (h6 : N * (R * D)^2 + Fintype.card J * (2 * exp (-(r:ℝ)*R^2/2) * (D:ℝ)^2) ≤ c^2/48)
    (h7 : D*(q*C) ≤ c^2/48)
    (h8 : D*A ≤ e/4) (h9 : N*(D*A)^2 ≤ (e/4)^2)
    (h10 : R * (D*A) ≤ f/4)
    (h11 : N * (R * (D*A))^2 + Fintype.card J * (2 * exp (-(r:ℝ)*R^2/2) * (D*A)^2) ≤
      (f/4)^2) (s : ℝ) (u : ℕ) :
    let p₀ := exp (1-s) * exp (5/16)
    let p₁ := (exp (1-s) + Fintype.card J * (2 * exp (-(r:ℝ)*R^2/2))) * exp (5/16)
    (sampleLaw r d m).real {z | ¬ (
      √(((G z)ᵀ * G z).trace) < a*s ∧
      (‖∑ j ∈ I, vecMulVec (K z j).val (K z j).val‖ ≤ C → ‖G z‖ < c*s) ∧
      (∀ l, ‖((G z)ᵀ).toEuclideanLin (V z l).val‖ < b*s + 2*D) ∧
      (∀ p, (∀ j, p ≠ j → |⟪(K z p).val,(K z j).val⟫_ℝ| ≤ A) →
        (Finset.univ.filter fun i => p ∈ L z i (B z i)).card ≤ u →
        ‖(G z).toEuclideanLin (K z p).val‖ < e*s + q + u) ∧
      (∀ p l, (∀ j, p ≠ j → |⟪(K z p).val,(K z j).val⟫_ℝ| ≤ A) →
        (Finset.univ.filter fun i => p ∈ L z i (B z i)).card ≤ u →
        (∀ i : J, |⟪(V z l).val,(B z i).val⟫_ℝ - (if i.val = l then 1 else 0)| ≤ R) →
        |⟪(V z l).val,(G z).toEuclideanLin (K z p).val⟫_ℝ -
          (∑ i : J, (if i.val = l then (1:ℝ) else 0) *
            (if p ∈ L z i (B z i) then 1 else 0))| < f*s + 2*(D*A) + q + u*R))} ≤
      p₀ + (4 * (r + d : ℝ) * exp (-s) + (m*p₁ + (m*p₀ + m*(m*p₁)))) := by
  have hj (z : Sample r d m) (j) :
      (∑ i, (spherical r).real {t | j ∈ L z i t}) ≤ q :=
    (danger_budget E (fun _ => W z) D ht hg hcap j).trans (hcost j)
  have hN (z : Sample r d m) :
      (∑ i, ∑ j, (spherical r).real {t | j ∈ L z i t}) ≤ N :=
    (danger_total E (fun _ => W z) D ht hg hcap hcost).trans hn
  exact batch_all J L (test_list_measurable J E S hS) (test_list_fixed J E S hf)
    (fun _ _ _ => danger_size) hN hp I ha hR hq
    (fun _ i _ _ hx => hI i (danger_mem hx).1) hj hb hc he hF h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 s u
end CausalEraseGatesRaiseLinearAttentionRecall
