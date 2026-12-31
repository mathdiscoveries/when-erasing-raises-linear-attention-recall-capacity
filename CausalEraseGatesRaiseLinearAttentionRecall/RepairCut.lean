/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.AdvanceErase

/-!
# Common Frobenius cutoff in the two repair modes
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
variable {p d m r : ℕ} {Γ : ℝ} {M : Matrix (Fin p) (Fin d) ℝ}

/-- In either repair mode drop a design exceeding its Frobenius budget. -/
@[expose] noncomputable def repairCut (Γ : ℝ) (M : Matrix (Fin p) (Fin d) ℝ) :=
  if √((Mᵀ*M).trace) ≤ Γ then M else 0

theorem cut_small (hm : √((Mᵀ*M).trace) ≤ Γ) : repairCut Γ M = M := ite_eq_left hm

theorem cut_size (h : 0 ≤ Γ) :
    √(((repairCut Γ M)ᵀ * repairCut Γ M).trace) ≤ Γ := by
  unfold repairCut
  split
  · assumption
  · simpa

theorem cut_symmetric {H : Matrix (Fin d) (Fin d) ℝ} (hh : H.IsHermitian) :
    (repairCut Γ H).IsHermitian := by
  unfold repairCut
  split
  · exact hh
  · simp

theorem cut_measurable {F : Sample r d m → Matrix (Fin p) (Fin d) ℝ} (hm : Measurable F) :
    Measurable fun x => repairCut Γ (F x) := by
  have ht : Measurable fun x => √(((F x)ᵀ * F x).trace) := by
    have he (i j) : Measurable fun x => F x i j := hm.eval_matrix
    simp only [trace,diag_apply,Matrix.mul_apply,transpose_apply]
    fun_prop
  exact Measurable.ite (measurableSet_le ht measurable_const) hm measurable_const
end CausalEraseGatesRaiseLinearAttentionRecall
