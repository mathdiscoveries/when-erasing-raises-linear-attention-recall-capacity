/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.TestBatch
public import CausalEraseGatesRaiseLinearAttentionRecall.RepairBatch

/-!
# Uniform bounds for different block sizes
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d m D : ℕ}
local notation "K" => (fun (z : Sample r d m) i => Prod.fst (z i))
local notation "V" => (fun (z : Sample r d m) i => Prod.snd (z i))

/-- The five estimates for one centered batch, with the covariance,
coherence and incidence tests kept as implications. The five right-hand
sides are the actual thresholds after multiplication by the tail parameter. -/
@[expose] def BatchBounds (z : Sample r d m) (I J : Finset (Fin m)) (L : J → Finset (Fin m))
    (G : Matrix (Fin r) (Fin d) ℝ) (u : ℕ) (A R C a b c e f : ℝ) : Prop :=
  √(((G)ᵀ * G).trace) < a ∧
  (‖∑ j ∈ I, vecMulVec (K z j).val (K z j).val‖ ≤ C → ‖G‖ < c) ∧
  (∀ l, ‖((G)ᵀ).toEuclideanLin (V z l).val‖ < b) ∧
  (∀ p, (∀ j, p ≠ j → |⟪(K z p).val,(K z j).val⟫_ℝ| ≤ A) →
    (Finset.univ.filter fun i => p ∈ L i).card ≤ u →
    ‖(G).toEuclideanLin (K z p).val‖ < e) ∧
  (∀ p l, (∀ j, p ≠ j → |⟪(K z p).val,(K z j).val⟫_ℝ| ≤ A) →
    (Finset.univ.filter fun i => p ∈ L i).card ≤ u →
    (∀ i : J, |⟪(V z l).val,(z i.val).2.val⟫_ℝ - (if i.val = l then 1 else 0)| ≤ R) →
    |⟪(V z l).val,(G).toEuclideanLin (K z p).val⟫_ℝ -
      (∑ i : J, (if i.val = l then (1:ℝ) else 0) *
        (if p ∈ L i then 1 else 0))| < f)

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
/-- A common probability budget for union bounds over unequal block sizes. -/
theorem uniform_batch (I : Finset (Fin m)) (hI : ∀ i, E i ⊆ I)
    (ht : 0 < τ) (hg : 0 ≤ g) (hcap : 2*U*g ≤ r*τ^2)
    (hcost : ∀ j, ((Finset.univ.filter fun i => j ∈ E i).card:ℝ) * exp (-g) ≤ q)
    {N a A R C b c e f : ℝ} (hn : (m:ℝ)*q ≤ N)
    (hp : 0 < a) (ha : 0 ≤ A) (hR : 0 ≤ R) (hq : 0 ≤ q)
    (hb : 0 < b) (hc : 0 < c) (he : 0 < e) (hF : 0 < f)
    (h1 : (D:ℝ) ≤ a/4) (h2 : N*(D:ℝ)^2 ≤ (a/4)^2)
    (h3 : R * D ≤ b/4)
    (h4 : N * (R * D)^2 + (m:ℝ) * (2 * exp (-(r:ℝ)*R^2/2) * (D:ℝ)^2) ≤ (b/4)^2)
    (h5 : (D:ℝ) ≤ c/128)
    (h6 : N * (R * D)^2 + (m:ℝ) * (2 * exp (-(r:ℝ)*R^2/2) * (D:ℝ)^2) ≤ c^2/48)
    (h7 : D*(q*C) ≤ c^2/48)
    (h8 : D*A ≤ e/4) (h9 : N*(D*A)^2 ≤ (e/4)^2)
    (h10 : R * (D*A) ≤ f/4)
    (h11 : N * (R * (D*A))^2 + (m:ℝ) * (2 * exp (-(r:ℝ)*R^2/2) * (D*A)^2) ≤
      (f/4)^2) (s : ℝ) (u : ℕ) :
    let p₀ := exp (1-s) * exp (5/16)
    let p₁ := (exp (1-s) + (m:ℝ) * (2 * exp (-(r:ℝ)*R^2/2))) * exp (5/16)
    (sampleLaw r d m).real {z | ¬ BatchBounds z I J (fun i => L z i (B z i))
      (repairBatch J E U τ S D z) u A R C (a*s) (b*s+2*D) (c*s) (e*s+q+u)
      (f*s+2*(D*A)+q+u*R)} ≤
      p₀ + (4 * (r + d : ℝ) * exp (-s) + (m*p₁ + (m*p₀ + m*(m*p₁)))) := by
  have hj : (Fintype.card J : ℝ) ≤ m := by
    simp only [Fintype.card_coe]
    exact_mod_cast (J.card_le_univ.trans_eq (Fintype.card_fin m))
  have hh (t : ℝ) :
      N * (R * t)^2 + Fintype.card J * (2 * exp (-(r:ℝ)*R^2/2) * t^2) ≤
        N * (R * t)^2 + (m:ℝ) * (2 * exp (-(r:ℝ)*R^2/2) * t^2) :=
    add_le_add_right (mul_le_mul_of_nonneg_right hj (by positivity)) _
  have h := test_batch_all J E S hS hf I hI ht hg hcap hcost hn hp ha hR hq hb hc he hF
    h1 h2 h3 ((hh D).trans h4) h5 ((hh D).trans h6) h7 h8 h9 h10 ((hh _).trans h11) s u
  dsimp only at h ⊢
  apply le_trans h
  gcongr

end CausalEraseGatesRaiseLinearAttentionRecall
