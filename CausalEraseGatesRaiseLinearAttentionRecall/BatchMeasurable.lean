/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.BatchTransfer
public import CausalEraseGatesRaiseLinearAttentionRecall.DangerMeasurable

/-!
# Measurability of realized list tests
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

omit [NeZero r] [NeZero d] in
include hm in
theorem batch_member (i : J) (j : Fin m) :
    MeasurableSet {z | j ∈ L z i (B z i)} :=
  (measurable_id.prodMk (show Measurable fun z => B z i by fun_prop)) (hm i j)

omit [NeZero r] [NeZero d] in
include hm in
theorem batch_count (j : Fin m) (u : ℕ) :
    MeasurableSet {z | (Finset.univ.filter fun i => j ∈ L z i (B z i)).card ≤ u} := by
  refine measurable_selection (fun z => Finset.univ.filter fun i => j ∈ L z i (B z i))
    (fun i => ?_) (fun s => s.card ≤ u)
  simpa using batch_member J L hm i j

omit [NeZero r] [NeZero d] in
theorem repair_eval_continuous :
    Continuous (fun x : Matrix (Fin r) (Fin d) ℝ × Direction d =>
      x.1.toEuclideanLin x.2.val) := by
  let f : Matrix (Fin r) (Fin d) ℝ ≃ₗ[ℝ]
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin r)) :=
    Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap
  have hc : Continuous f := f.toLinearMap.continuous_of_finiteDimensional
  exact (hc.comp continuous_fst).clm_apply (by fun_prop : Continuous
    fun x : Matrix (Fin r) (Fin d) ℝ × Direction d => x.2.val)

omit [NeZero r] [NeZero d] in
theorem repair_eval_measurable {α : Type} [MeasurableSpace α]
    {f : α → Matrix (Fin r) (Fin d) ℝ} {g : α → Direction d}
    (hf' : Measurable f) (hg : Measurable g) :
    Measurable fun z => (f z).toEuclideanLin (g z).val :=
  by
    have h := (repair_eval_continuous (r := r) (d := d)).measurable.comp (hf'.prodMk hg)
    simp only [Function.comp_def] at h
    exact h

omit [NeZero d] in
include hm in
theorem batch_apply (p : Fin m) :
    Measurable fun z => (G z).toEuclideanLin (K z p).val :=
  repair_eval_measurable (batch_measurable J L hm) (show Measurable fun z => K z p by fun_prop)

omit [NeZero r] [NeZero d] in
theorem batch_key_event (p : Fin m) (A : ℝ) :
    MeasurableSet {z | ∀ j, p ≠ j → |⟪(K z p).val,(K z j).val⟫_ℝ| ≤ A} := by
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le (by fun_prop) measurable_const
end CausalEraseGatesRaiseLinearAttentionRecall
