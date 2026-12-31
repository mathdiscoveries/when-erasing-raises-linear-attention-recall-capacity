/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.FlatRates

/-!
# Measurability of the simultaneous flat combination estimates
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
variable {r d m : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin r)
local notation "D" => ((Fin m → Direction d) × (Fin m → Direction r))

/-- A strict violation either in the full matrix or after contraction onto
at most κ min(r,d) rows. -/
@[expose] def flatFailure (r d m : ℕ) (T η κ : ℝ) :
    Set ((Fin m → Direction d) × (Fin m → Direction r)) :=
  {z | (∃ a : FlatCoefficients m T,
    √(1+η) < ‖flatRows z.1 z.2 (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin r))) a.val‖) ∨
    ∃ l : ℕ, (l:ℝ) ≤ κ*(min r d:ℕ) ∧
      ∃ X : EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin r), ‖X‖ ≤ 1 ∧
        ∃ a : FlatCoefficients m T, η < ‖flatRows z.1 z.2 X a.val‖}

theorem flat_open (T η κ : ℝ) : IsOpen (flatFailure r d m T η κ) := by
  have ho {l : ℕ} (X : EuclideanSpace ℝ (Fin l) →L[ℝ] V) (s : ℝ) :
      IsOpen {z : D | ∃ a : FlatCoefficients m T, s < ‖flatRows z.1 z.2 X a.val‖} := by
    rw [Set.ofPred_exists]
    refine isOpen_iUnion fun a => isOpen_lt continuous_const (Continuous.norm ?_)
    simp only [flatRows,LinearMap.coe_mk,AddHom.coe_mk]
    fun_prop
  unfold flatFailure
  rw [Set.ofPred_or]
  refine (ho _ _).union ?_
  rw [Set.ofPred_exists]
  refine isOpen_iUnion fun l => ?_
  by_cases hl : (l:ℝ) ≤ κ*(min r d:ℕ)
  · simp only [hl,true_and,Set.ofPred_exists]
    refine isOpen_iUnion fun X => ?_
    by_cases hX : ‖X‖ ≤ 1
    · simpa only [hX,true_and,Set.ofPred_exists] using ho X η
    · simp [hX]
  · simp only [hl,false_and]; simp

theorem covariance_closed : IsClosed {y : Fin m → Direction d | ∀ x : Direction d,
    projectionEnergy y Finset.univ x.val ≤ 2*(m:ℝ)} := by
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun x => isClosed_le ?_ continuous_const
  unfold projectionEnergy
  fun_prop

end CausalEraseGatesRaiseLinearAttentionRecall
