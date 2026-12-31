/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.BatchMeasurable
public import CausalEraseGatesRaiseLinearAttentionRecall.ListOperator
public import CausalEraseGatesRaiseLinearAttentionRecall.KeyCovariance

/-!
# Operator estimate for a repair batch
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

/-- The operator test only imposes the covariance condition on the keys.
No restriction on the observed batch values is needed. -/
theorem batch_operator (I : Finset (Fin m)) {q C R : ℝ} (hq : 0 ≤ q)
    (hi : ∀ z i t, L z i t ⊆ I)
    (hj : ∀ z, ∀ j ∈ I, (∑ i, (spherical r).real {t | j ∈ L z i t}) ≤ q)
    (hR : 0 ≤ R) (hu : (D:ℝ) ≤ a/128)
    (hv : N * (R * D)^2 + Fintype.card J * (2 * exp (-(r:ℝ)*R^2/2) * (D:ℝ)^2) ≤ a^2/48)
    (hw : D*(q*C) ≤ a^2/48) (s : ℝ) :
    (sampleLaw r d m).real {z |
      ‖∑ j ∈ I, vecMulVec (K z j).val (K z j).val‖ ≤ C ∧ a*s ≤ ‖G z‖} ≤
      4 * (r + d : ℝ) * exp (-s) := by
  let _ := spherical_probability r
  refine batch_transfer J L hf (fun k _ _ M =>
    ‖∑ j ∈ I, vecMulVec (k j).val (k j).val‖ ≤ C ∧ a*s ≤ ‖M‖)
    ((measurableSet_le (keys_covariance_measurable (k := K) (fun j => by fun_prop) I).norm
      measurable_const).inter (measurableSet_le measurable_const (batch_measurable J L hm).norm))
    (by positivity) ?_
  intro z
  by_cases hk : ‖∑ j ∈ I, vecMulVec (K z j).val (K z j).val‖ ≤ C
  · exact (measureReal_mono (fun _ hx => hx.2) (measure_ne_top _ _)).trans
      (list_operator (K z) (L z) (batch_frozen J L hm z) (hl z) (hn z)
        I hq (hi z) (hj z) (fun v => (keys_quadratic (K z) I v).trans hk) hR hp hu hv hw s)
  simp only [hk,false_and,Set.ofPred_false,measureReal_empty]
  positivity
end CausalEraseGatesRaiseLinearAttentionRecall
