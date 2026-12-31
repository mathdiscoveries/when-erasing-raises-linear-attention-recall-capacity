/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.SumSection
public import CausalEraseGatesRaiseLinearAttentionRecall.CorrectionTest

/-!
# Conditioning the centered sum on omitted pairs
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

omit [NeZero r] [NeZero d] in
include hm in
theorem weighted_measurable : Measurable (N J) := by
  refine Measurable.add (Finset.measurable_fun_sum _ fun i _ => ?_) ((measurable_const (a := (J.card:ℝ)/T)).smul hm)
  have hw : Continuous (fun z : Matrix (Fin r) (Fin d) ℝ × Ω =>
      c - (r:ℝ)*d/T * (z.2.2.val ⬝ᵥ (z.1 *ᵥ z.2.1.val))) := by
    simp only [dotProduct,mulVec]
    fun_prop
  exact (hw.measurable.comp (hm.prodMk (measurable_pi_apply i))).smul
    (rank_continuous.measurable.comp (measurable_pi_apply i))

include hm hf in
/-- Condition on all pairs outside I, including the query and rival
when evaluating a score. The drift scales with the size of I. -/
theorem weighted_section (I : Finset (Fin m)) (hi : I ⊆ J)
    (F : Sample r d m → Matrix (Fin r) (Fin d) ℝ → ℝ)
    (hF : ∀ x y, (∀ i, i ∉ I → x i = y i) → F x = F y)
    (hM : ∀ H : Sample r d m → Matrix (Fin r) (Fin d) ℝ, Measurable H →
      Measurable fun x => F x (H x))
    (hp : 0 ≤ p)
    (h : ∀ x, (Measure.pi fun _ : I => μ).real {z |
      a ≤ F x ((∑ i, Y x (z i)) + ((Fintype.card I:ℝ)/T) • G x)} ≤ p) :
    (sampleLaw r d m).real {x | ¬ F x (N I x) < a} ≤ p := by
  let _ := spherical_probability r
  let _ := spherical_probability d
  have hg (x y) (hxy : ∀ i, i ∉ I → x i = y i) : G x = G y :=
    hf x y fun i hn => hxy i (mt (@hi i) hn)
  simp only [not_lt]
  refine sum_section μ I Y ?_
    (fun x Z => a ≤ F x (Z + ((I.card:ℝ)/T) • G x)) ?_
    (measurableSet_le measurable_const (hM _ (weighted_measurable I G hm))) hp ?_
  · intro x y hxy
    simp only [hg x y hxy]
  · intro x y hxy
    rw [hg x y hxy,hF x y hxy]
  · intro x
    simpa only [Fintype.card_coe] using h x
end CausalEraseGatesRaiseLinearAttentionRecall
