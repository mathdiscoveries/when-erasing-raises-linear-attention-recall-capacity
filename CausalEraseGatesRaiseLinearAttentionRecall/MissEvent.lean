/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.CrossingWindow
public import CausalEraseGatesRaiseLinearAttentionRecall.OldRegular
public import CausalEraseGatesRaiseLinearAttentionRecall.Measurable

/-!
# Measurability of the failure of a late crossing
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
open scoped InnerProductSpace RealInnerProductSpace Matrix.Norms.Frobenius
variable {r d m N : ℕ} {ϑ γ : ℝ} {f : Fin m → Fin N}
    {J : Finset (Fin N)} {S : Sample r d N → Matrix (Fin r) (Fin d) ℝ}

theorem miss_measurable (f : Fin m → Fin N) (J : Finset (Fin N)) (ϑ γ : ℝ)
    (hS : ∀ i j, Measurable fun z => S z i j) :
    MeasurableSet {z : Sample r d N | 0 < ‖S z‖ ∧ ¬ ∃ i : Fin m,
      |(z (f i)).2.val ⬝ᵥ (S z *ᵥ (z (f i)).1.val)| ≤ 2/√ϑ*‖S z‖/√m ∧
      (r:ℝ)*(∑ b, ((S z)ᵀ *ᵥ (z (f i)).2.val) b ^ 2) ≤ 2*‖S z‖^2/ϑ ∧
      ∃ j ∈ J, 0 ≤ ⟪(z (f i)).1.val,(z j).1.val⟫_ℝ ∧
        (z (f i)).2.val ⬝ᵥ (S z *ᵥ (z (f i)).1.val) + γ*√(log ((r:ℝ)*d)/((r:ℝ)*d))*‖S z‖ ≤
          (z j).2.val ⬝ᵥ (S z *ᵥ (z (f i)).1.val)} := by
  have hn : Measurable (fun z => ‖S z‖) := by
    simp only [Matrix.frobenius_norm_def]
    fun_prop
  have hscore (i j : Fin N) :
      Measurable fun z => (z j).2.val ⬝ᵥ (S z *ᵥ (z i).1.val) :=
    Finset.measurable_fun_sum Finset.univ fun a _ =>
      (value_coord j a).mul (Finset.measurable_fun_sum Finset.univ fun b _ =>
        (hS a b).mul (key_coord i b))
  have hsq (i : Fin N) : Measurable fun z =>
      (r:ℝ)*(∑ b, ((S z)ᵀ *ᵥ (z i).2.val) b ^ 2) := by
    simp only [mulVec,dotProduct,transpose_apply]
    fun_prop
  rw [Set.ofPred_and]
  refine (measurableSet_lt measurable_const hn).inter ?_
  apply MeasurableSet.compl
  change MeasurableSet {z : Sample r d N | ∃ i : Fin m,
      |(z (f i)).2.val ⬝ᵥ (S z *ᵥ (z (f i)).1.val)| ≤ 2/√ϑ*‖S z‖/√m ∧
      (r:ℝ)*(∑ b, ((S z)ᵀ *ᵥ (z (f i)).2.val) b ^ 2) ≤ 2*‖S z‖^2/ϑ ∧
      ∃ j ∈ J, 0 ≤ ⟪(z (f i)).1.val,(z j).1.val⟫_ℝ ∧
        (z (f i)).2.val ⬝ᵥ (S z *ᵥ (z (f i)).1.val) + γ*√(log ((r:ℝ)*d)/((r:ℝ)*d))*‖S z‖ ≤
          (z j).2.val ⬝ᵥ (S z *ᵥ (z (f i)).1.val)}
  simp only [Set.ofPred_exists,Set.ofPred_and]
  apply MeasurableSet.iUnion
  intro i
  refine (measurableSet_le (hscore (f i) (f i)).norm (by fun_prop)).inter
    ((measurableSet_le (hsq (f i)) (by fun_prop)).inter ?_)
  apply MeasurableSet.iUnion
  intro j
  refine (measurable_const (a := j ∈ J)).setOf.inter ((measurableSet_le measurable_const (by fun_prop)).inter ?_)
  exact measurableSet_le ((hscore (f i) (f i)).add (measurable_const.mul hn)) (hscore (f i) j)

end CausalEraseGatesRaiseLinearAttentionRecall
