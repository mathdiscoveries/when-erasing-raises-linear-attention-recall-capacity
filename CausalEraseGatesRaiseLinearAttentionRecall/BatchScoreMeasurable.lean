/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.BatchMeasurable

/-!
# Measurability of the distinguished pole and its score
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

omit [NeZero d] [NeZero r] in
theorem batch_pole_event (l : Fin m) (R : ℝ) :
    MeasurableSet {z | ∀ i : J, |⟪(V z l).val,(B z i).val⟫_ℝ -
      (if i.val = l then 1 else 0)| ≤ R} := by
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  exact measurableSet_le (by fun_prop) measurable_const

omit [NeZero r] [NeZero d] in
include hm in
theorem batch_indicator_measurable (l p : Fin m) :
    Measurable fun z => ∑ i : J, (if i.val = l then (1:ℝ) else 0) *
      (if p ∈ L z i (B z i) then 1 else 0) := by
  refine Finset.measurable_fun_sum _ fun i _ => measurable_const.mul ?_
  exact Measurable.ite (batch_member J L hm i p) measurable_const measurable_const

omit [NeZero d] in
include hm in
theorem batch_score_measurable (l p : Fin m) :
    Measurable fun z => ⟪(V z l).val,(G z).toEuclideanLin (K z p).val⟫_ℝ := by
  have hc : Continuous (fun w : Direction r × EuclideanSpace ℝ (Fin r) =>
    ⟪w.1.val,w.2⟫_ℝ) := by fun_prop
  have h := hc.measurable.comp ((show Measurable fun z => V z l by fun_prop).prodMk
    (batch_apply J L hm p))
  simp only [Function.comp_def] at h
  exact h
end CausalEraseGatesRaiseLinearAttentionRecall
