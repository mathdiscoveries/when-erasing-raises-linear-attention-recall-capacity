/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.WeightedSection
public import CausalEraseGatesRaiseLinearAttentionRecall.WeightedFrobenius
public import CausalEraseGatesRaiseLinearAttentionRecall.WeightedOperator
public import CausalEraseGatesRaiseLinearAttentionRecall.BatchAll

/-!
# Write fluctuations in the two matrix norms
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d m : ℕ} [NeZero r] [NeZero d] (J : Finset (Fin m))
  (G : Sample r d m → Matrix (Fin r) (Fin d) ℝ)
  (hm : Measurable G) (hf : ∀ x y, (∀ i, i ∉ J → x i = y i) → G x = G y)
  {c T R B p a : ℝ}
local notation "Ω" => Direction d × Direction r
local notation "μ" => (Measure.prod (spherical d) (spherical r))
local notation "W" => (fun x (z : Ω) => c - (r:ℝ)*d/T *
  (WithLp.ofLp (Subtype.val (Prod.snd z)) ⬝ᵥ (G x *ᵥ WithLp.ofLp (Subtype.val (Prod.fst z)))))
local notation "Y" => (fun x (z : Ω) => W x z • vecMulVec
  (WithLp.ofLp (Subtype.val (Prod.snd z))) (WithLp.ofLp (Subtype.val (Prod.fst z))))
local notation "N" => (fun (I : Finset (Fin m)) (x : Sample r d m) =>
  (∑ i ∈ I, Y x (x i)) + ((Finset.card I:ℝ)/T) • G x)
local notation "K" => (fun (x : Sample r d m) i => Prod.fst (x i))
local notation "V" => (fun (x : Sample r d m) i => Prod.snd (x i))

include hm hf in
theorem epoch_norm_noise (hb : ∀ x z, |W x z| ≤ B) (hr : 0 ≤ R)
    (ht : ∀ x, (μ).real {z | R < |W x z|} ≤ p) (hp : 0 ≤ p) (ha : 0 < a)
    (hB : 0 ≤ B) {b : ℝ} (hpos : 0 < b)
    (hu : R ≤ a/4)
    (hv : J.card * R^2 + J.card * (p * B^2) ≤ (a/4)^2)
    (h1 : R ≤ b/128) (h2 : J.card * (R^2/r) ≤ b^2/48)
    (h3 : J.card * (R^2/d) ≤ b^2/48) (s : ℝ) :
    (sampleLaw r d m).real {x | ¬ (
      √(((N J x)ᵀ * N J x).trace) < a*s ∧
      ‖N J x‖ < b*s + J.card * (p*B))} ≤
      (exp (1-s) + J.card*p) * exp (5/16) +
      (4 * (r + d : ℝ) * exp (-s) + J.card*p) := by
  let _ := sampleLaw_probability r d m
  apply failure_pair
  · refine weighted_section (c := c) (T := T) J G hm hf J (Finset.Subset.refl _)
      (fun _ Z => √((Zᵀ * Z).trace)) (fun _ _ _ => rfl) ?_ (by positivity) ?_
    · intro H hH
      have hh : Continuous (fun Z : Matrix (Fin r) (Fin d) ℝ => √((Zᵀ * Z).trace)) := by
        simp only [trace,diag_apply,mul_apply,transpose_apply]
        fun_prop
      exact hh.measurable.comp hH
    intro x
    simpa only [Fintype.card_coe] using weighted_frobenius (ι := ↥J) (G x) (hb x)
      (ht x) hp ha hu (by simpa only [Fintype.card_coe] using hv) s
  refine weighted_section (c := c) (T := T) J G hm hf J (Finset.Subset.refl _)
    (fun _ Z => ‖Z‖) (fun _ _ _ => rfl) (fun _ h => h.norm) (by positivity) ?_
  intro x
  simpa only [Fintype.card_coe] using weighted_operator (ι := ↥J) (G x) (hb x)
    hB hr (ht x) hpos h1 (by simpa only [Fintype.card_coe] using h2)
      (by simpa only [Fintype.card_coe] using h3) s
end CausalEraseGatesRaiseLinearAttentionRecall
