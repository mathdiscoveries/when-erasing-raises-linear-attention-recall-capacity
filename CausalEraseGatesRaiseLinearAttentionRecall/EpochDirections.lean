/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.WeightedSection
public import CausalEraseGatesRaiseLinearAttentionRecall.WeightedDirections
public import CausalEraseGatesRaiseLinearAttentionRecall.BatchAll

/-!
# Simultaneous write estimates omitting the tested index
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
theorem epoch_apply (hb : ∀ x z, |W x z| ≤ B) (hr : 0 ≤ R)
    (ht : ∀ x, (μ).real {z | R < |W x z|} ≤ p) (hp : 0 ≤ p) (ha : 0 < a)
    {A : ℝ} (hA : 0 ≤ A) (hu : R*A ≤ a/4)
    (hv : J.card * (R*A)^2 +
      J.card * ((p+2*exp (-(d:ℝ)*A^2/2)) * B^2) ≤ (a/4)^2) (s : ℝ) :
    (sampleLaw r d m).real {x | ¬ ∀ i,
      ‖(N (J.erase i) x).toEuclideanLin (K x i).val‖ < a*s} ≤
      m*((exp (1-s) + J.card*(p+2*exp (-(d:ℝ)*A^2/2))) * exp (5/16)) := by
  let _ := sampleLaw_probability r d m
  apply failure_all
  intro i
  have hc : (Fintype.card (J.erase i):ℝ) ≤ J.card := by
    rw [Fintype.card_coe]
    exact_mod_cast Finset.card_le_card (Finset.erase_subset i J)
  refine weighted_section (c := c) (T := T) J G hm hf (J.erase i) (Finset.erase_subset _ _)
    (fun x Z => ‖Z.toEuclideanLin (K x i).val‖) ?_ ?_ (by positivity) ?_
  · intro x y he
    simp only [he i (Finset.notMem_erase _ _)]
  · intro H hH
    exact (repair_eval_measurable hH
      (show Measurable fun x => K x i by fun_prop)).norm
  intro x
  refine (weighted_apply (ι := ↥(J.erase i)) (G x) (hb x) hr (ht x) hp ha (K x i)
    hA hu ?_ s).trans ?_
  · refine le_trans ?_ hv
    gcongr
  gcongr

include hm hf in
theorem epoch_transpose (hb : ∀ x z, |W x z| ≤ B) (hr : 0 ≤ R)
    (ht : ∀ x, (μ).real {z | R < |W x z|} ≤ p) (hp : 0 ≤ p) (ha : 0 < a)
    {A : ℝ} (hA : 0 ≤ A) (hu : R*A ≤ a/4)
    (hv : J.card * (R*A)^2 +
      J.card * ((p+2*exp (-(r:ℝ)*A^2/2)) * B^2) ≤ (a/4)^2) (s : ℝ) :
    (sampleLaw r d m).real {x | ¬ ∀ i,
      ‖((N (J.erase i) x)ᵀ).toEuclideanLin (V x i).val‖ < a*s} ≤
      m*((exp (1-s) + J.card*(p+2*exp (-(r:ℝ)*A^2/2))) * exp (5/16)) := by
  let _ := sampleLaw_probability r d m
  apply failure_all
  intro i
  have hc : (Fintype.card (J.erase i):ℝ) ≤ J.card := by
    rw [Fintype.card_coe]
    exact_mod_cast Finset.card_le_card (Finset.erase_subset i J)
  refine weighted_section (c := c) (T := T) J G hm hf (J.erase i) (Finset.erase_subset _ _)
    (fun x Z => ‖(Zᵀ).toEuclideanLin (V x i).val‖) ?_ ?_ (by positivity) ?_
  · intro x y he
    simp only [he i (Finset.notMem_erase _ _)]
  · intro H hH
    exact (repair_eval_measurable (transpose_measurable hH)
      (show Measurable fun x => V x i by fun_prop)).norm
  intro x
  refine (weighted_transpose (ι := ↥(J.erase i)) (G x) (hb x) hr (ht x) hp ha (V x i)
    hA hu ?_ s).trans ?_
  · refine le_trans ?_ hv
    gcongr
  gcongr
end CausalEraseGatesRaiseLinearAttentionRecall
