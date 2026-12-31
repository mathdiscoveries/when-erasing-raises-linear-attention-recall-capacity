/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.BatchMeasurable
public import CausalEraseGatesRaiseLinearAttentionRecall.ListAdjoint
public import CausalEraseGatesRaiseLinearAttentionRecall.MatrixMoment

/-!
# Adjoint and Frobenius bounds for a repair batch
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

theorem batch_adjoint (l : Fin m) {R : ℝ} (hR : 0 ≤ R) (hu : R * D ≤ a/4)
    (hv : N * (R * D)^2 + Fintype.card J * (2 * exp (-(r:ℝ)*R^2/2) * (D:ℝ)^2) ≤
      (a/4)^2) (s : ℝ) :
    (sampleLaw r d m).real {z | a*s + 2*D ≤ ‖((G z)ᵀ).toEuclideanLin (V z l).val‖} ≤
      (exp (1-s) + Fintype.card J * (2 * exp (-(r:ℝ)*R^2/2))) * exp (5/16) := by
  let _ := spherical_probability r
  refine batch_transfer J L hf (fun _ v _ M => a*s + 2*D ≤ ‖(Mᵀ).toEuclideanLin (v l).val‖)
    (measurableSet_le measurable_const
      (repair_eval_measurable (transpose_measurable (batch_measurable J L hm))
        (show Measurable fun z => V z l by fun_prop)).norm) (by positivity) ?_
  intro z
  by_cases h : l ∈ J
  · simp only [dite_eq_left h]
    exact list_sampled_adjoint (K z) (L z) (batch_frozen J L hm z) (hl z)
      ⟨l,h⟩ (hn z) hR hp hu hv s
  · simp only [dite_eq_right h]
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
      (list_adjoint (K z) (L z) (batch_frozen J L hm z) (hl z) (V z l) (hn z) hR hp hu hv s)
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    exact le_trans (le_add_of_nonneg_right (by positivity)) hx

theorem batch_frobenius (hu : (D:ℝ) ≤ a/4) (hv : N*(D:ℝ)^2 ≤ (a/4)^2) (s : ℝ) :
    (sampleLaw r d m).real {z | a*s ≤ √(((G z)ᵀ * G z).trace)} ≤
      exp (1-s) * exp (5/16) := by
  have hc : Continuous fun M : Matrix (Fin r) (Fin d) ℝ => √((Mᵀ * M).trace) := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply]
    fun_prop
  refine batch_transfer J L hf (fun _ _ _ M => a*s ≤ √((Mᵀ * M).trace))
    (measurableSet_le measurable_const (hc.measurable.comp (batch_measurable J L hm)))
    (by positivity) fun z => ?_
  exact list_frobenius (K z) (L z) (batch_frozen J L hm z) (hl z) (hn z) hp hu hv s
end CausalEraseGatesRaiseLinearAttentionRecall
