/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.BatchMeasurable
public import CausalEraseGatesRaiseLinearAttentionRecall.CorrectionImage

/-!
# Image estimate for a repair batch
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
include hm hf hl hn hp

variable (p : Fin m) {A q : ℝ} (ha : 0 ≤ A)
  (hq : ∀ z, (∑ i, (spherical r).real {t | p ∈ L z i t}) ≤ q)
include ha hq

theorem batch_image (hu : D*A ≤ a/4) (hv : N*(D*A)^2 ≤ (a/4)^2)
    (s : ℝ) (u : ℕ) :
    (sampleLaw r d m).real {z |
      (∀ j, p ≠ j → |⟪(K z p).val,(K z j).val⟫_ℝ| ≤ A) ∧
      (Finset.univ.filter fun i => p ∈ L z i (B z i)).card ≤ u ∧
      a*s + q + u ≤ ‖(G z).toEuclideanLin (K z p).val‖} ≤ exp (1-s) * exp (5/16) := by
  let _ := spherical_probability r
  refine batch_transfer J L hf (fun k _ W M =>
    (∀ j, p ≠ j → |⟪(k p).val,(k j).val⟫_ℝ| ≤ A) ∧
    (Finset.univ.filter fun i => p ∈ W i).card ≤ u ∧
    a*s + q + u ≤ ‖M.toEuclideanLin (k p).val‖)
    ((batch_key_event (r := r) (d := d) p A).inter ((batch_count J L hm p u).inter
      (measurableSet_le measurable_const (batch_apply J L hm p).norm))) (by positivity) ?_
  intro z
  by_cases hk : ∀ j, p ≠ j → |⟪(K z p).val,(K z j).val⟫_ℝ| ≤ A
  · exact (measureReal_mono (fun _ hx => hx.2) (measure_ne_top _ _)).trans
      (correction_image (K z) (L z) (batch_frozen J L hm z) (hl z) p ha hk
        (hn z) (hq z) hp hu hv s u)
  simp only [hk,false_and,Set.ofPred_false,measureReal_empty]
  positivity
end CausalEraseGatesRaiseLinearAttentionRecall
