/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.BatchMeasurable
public import CausalEraseGatesRaiseLinearAttentionRecall.DangerBudget

/-!
# Danger lists for a signed readout matrix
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
variable {C τ b q : ℝ}
local notation "W" => (fun (z : Sample r d m) j => Matrix.toEuclideanLin (S z)
  (Subtype.val (K z j)))
local notation "L" => (fun z (i : J) => dangerList D (E i) (W z) C τ)
local notation "G" => (fun z => listCorrection (K z) (L z) (B z))

omit [NeZero r] in
include hS in
theorem test_list_measurable (i : J) (j : Fin m) :
    MeasurableSet {p : Sample r d m × Direction r | j ∈ L p.1 i p.2} := by
  have hw (l : Fin m) : Measurable fun p : Sample r d m × Direction r => W p.1 l := by
    have h := (repair_eval_measurable (f := S) (g := fun z => K z l) hS
      (by fun_prop)).comp (show Measurable (Prod.fst : Sample r d m × Direction r → Sample r d m) from measurable_fst)
    simp only [Function.comp_def] at h
    exact h
  have h := danger_measurable (α := Sample r d m × Direction r)
    D (E i) (w := fun p => W p.1) (v := Prod.snd) hw measurable_snd C τ j
  exact h

omit [NeZero r] in
include hf in
theorem test_list_fixed (z z' : Sample r d m) (hk : ∀ i, (z' i).1 = (z i).1)
    (hv : ∀ i ∉ J, (z' i).2 = (z i).2) : L z' = L z := by
  have he : W z' = W z := by funext j; simp only [hk,hf z z' hk hv]
  simp only [he]

include hS in
theorem test_correction_measurable : Measurable G :=
  batch_measurable J L (test_list_measurable J E S hS)

omit [NeZero r] in
theorem test_correction_fixed (z z' : Sample r d m) (hk : ∀ i, (z' i).1 = (z i).1)
    (hs : S z' = S z) (hv : ∀ i ∈ J, (z' i).2 = (z i).2) : G z' = G z := by
  have h2 : B z' = B z := funext fun i => hv i i.property
  simp only [h2,hs,hk]
end CausalEraseGatesRaiseLinearAttentionRecall
