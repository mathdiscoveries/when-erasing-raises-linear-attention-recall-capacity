/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.BatchImage
public import CausalEraseGatesRaiseLinearAttentionRecall.BatchScore
public import CausalEraseGatesRaiseLinearAttentionRecall.BatchAdjoint
public import CausalEraseGatesRaiseLinearAttentionRecall.BatchOperator
public import CausalEraseGatesRaiseLinearAttentionRecall.LatePair

/-!
# Simultaneous bounds for one centered batch
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d m D : ℕ} [NeZero r] [NeZero d]
  (J : Finset (Fin m)) (L : Sample r d m → J → Direction r → Finset (Fin m))
  (hm : ∀ i j, MeasurableSet {p : Sample r d m × Direction r | j ∈ L p.1 i p.2})
  (hf : ∀ z z' : Sample r d m, (∀ i, (z' i).1 = (z i).1) →
    (∀ i ∉ J, (z' i).2 = (z i).2) → L z' = L z)
local notation "K" => (fun (z : Sample r d m) i => Prod.fst (z i))
local notation "V" => (fun (z : Sample r d m) i => Prod.snd (z i))
local notation "B" => (fun (z : Sample r d m) (i : J) => Prod.snd (z (Subtype.val i)))
local notation "G" => (fun z => listCorrection (K z) (L z) (B z))

variable (hl : ∀ z i t, (L z i t).card ≤ D)
  {N a : ℝ} (hn : ∀ z, (∑ i, ∑ j, (spherical r).real {t | j ∈ L z i t}) ≤ N)
  (hp : 0 < a)

theorem failure_pair {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {P Q : Ω → Prop} {a b : ℝ} (hP : μ.real {x | ¬ P x} ≤ a)
    (hQ : μ.real {x | ¬ Q x} ≤ b) : μ.real {x | ¬ (P x ∧ Q x)} ≤ a+b := by
  rw [show {x | ¬ (P x ∧ Q x)} = {x | ¬ P x} ∪ {x | ¬ Q x} by ext; exact not_and_or]
  exact (measureReal_union_le _ _).trans (add_le_add hP hQ)

theorem failure_all {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {P : Ω → Fin m → Prop} {a : ℝ} (h : ∀ i, μ.real {x | ¬ P x i} ≤ a) :
    μ.real {x | ¬ ∀ i, P x i} ≤ m*a := by
  simpa only [Finset.mem_univ,forall_true_left,Finset.card_univ,Fintype.card_fin]
    using bad_family μ Finset.univ P (fun i _ => h i)

include hm hf hl hn hp in
/-- Simultaneous conditional estimates for one batch in a write epoch.
The hypotheses on the realized incidences and on coherence enter the
readout implications inside the event. -/
theorem batch_all (I : Finset (Fin m)) {A R q C b c e f : ℝ} (ha : 0 ≤ A) (hR : 0 ≤ R)
    (hq : 0 ≤ q) (hi : ∀ z i t, L z i t ⊆ I)
    (hj : ∀ z j, (∑ i, (spherical r).real {t | j ∈ L z i t}) ≤ q)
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
  let _ := sampleLaw_probability r d m
  intro p₀ p₁
  refine failure_pair ?_ (failure_pair ?_ (failure_pair (failure_all fun l => ?_)
    (failure_pair (failure_all fun p => ?_) (failure_all fun p => failure_all fun l => ?_))))
  · simp only [not_lt]
    exact batch_frobenius J L hm hf hl hn hp h1 h2 s
  · simp only [not_imp,not_lt]
    exact batch_operator J L hm hf hl hn hc I hq hi (fun z j _ => hj z j) hR h5 h6 h7 s
  · simp only [not_lt]
    exact batch_adjoint J L hm hf hl hn hb l hR h3 h4 s
  · simp only [not_imp,not_lt]
    exact batch_image J L hm hf hl hn he p ha (fun z => hj z p) h8 h9 s u
  · simp only [not_imp,not_lt]
    exact batch_score J L hm hf hl hn hF p ha (fun z => hj z p) l hR h10 h11 s u
end CausalEraseGatesRaiseLinearAttentionRecall
