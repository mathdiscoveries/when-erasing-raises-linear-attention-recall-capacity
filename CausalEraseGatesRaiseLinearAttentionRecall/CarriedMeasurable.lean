/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.BatchAll

/-!
# Measurability of the four tests on a carried sum
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace Matrix.Norms.L2Operator
variable {r d m : ℕ} (J : Finset (Fin m))
    (k : Sample r d m → J → EuclideanSpace ℝ (Fin d))
    (hm : ∀ t, Measurable fun z => k z t)
local notation "K" => (fun (z : Sample r d m) i => Prod.fst (z i))
local notation "V" => (fun (z : Sample r d m) i => Prod.snd (z i))
local notation "W" => (fun z : Sample r d m =>
  ∑ t : J, vecMulVec (WithLp.ofLp (Subtype.val (V z (Subtype.val t)))) (WithLp.ofLp (k z t)))

include hm in
theorem carried_measurable : Measurable W := by
  refine Finset.measurable_fun_sum _ fun t _ => ?_
  refine Measurable.of_eval_matrix _ fun i j => ?_
  simp only [vecMulVec_apply]
  have ht := hm t
  fun_prop

include hm in
theorem carried_event (i j : Fin m) (A a b e f s : ℝ) :
    let c := fun z (t : J) => if t.val = i then ⟪(K z i).val,k z t⟫_ℝ else 0
    let U := fun z => (W z).toEuclideanLin (K z i).val -
        ∑ t : J, c z t • (V z t.val).val
    MeasurableSet {z | (∀ t : J, t.val ≠ i → |⟪(K z i).val,k z t⟫_ℝ| ≤ A) ∧ ¬ (
      √(((W z)ᵀ * W z).trace) < a*s ∧
      ‖((W z)ᵀ).toEuclideanLin (V z j).val‖ < b*s + 2 ∧
      ‖U z‖ < e*s ∧ |⟪(V z j).val,U z⟫_ℝ| < f*s + 2*A)} := by
  intro c U
  have hw := carried_measurable J k hm
  have hc : Continuous fun M : Matrix (Fin r) (Fin d) ℝ => √((Mᵀ * M).trace) := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply]
    fun_prop
  have hu : Measurable U := by
    refine (repair_eval_measurable hw (show Measurable fun z => K z i by fun_prop)).sub
      (Finset.measurable_fun_sum _ fun t _ => ?_)
    have ht := hm t
    by_cases h : t.val = i <;> simp [c,h]
    fun_prop
  have hscore : Measurable fun z => |⟪(V z j).val,U z⟫_ℝ| := by fun_prop
  have hco : MeasurableSet {z | ∀ t : J, t.val ≠ i → |⟪(K z i).val,k z t⟫_ℝ| ≤ A} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ => ?_
    have ht := hm t
    exact measurableSet_le (by fun_prop) measurable_const
  exact MeasurableSet.inter hco (MeasurableSet.compl (MeasurableSet.inter
    (measurableSet_lt (hc.measurable.comp hw) measurable_const) (MeasurableSet.inter
    (measurableSet_lt (repair_eval_measurable (transpose_measurable hw)
      (show Measurable fun z => V z j by fun_prop)).norm measurable_const)
    (MeasurableSet.inter (measurableSet_lt hu.norm measurable_const)
      (measurableSet_lt hscore measurable_const)))))
end CausalEraseGatesRaiseLinearAttentionRecall
