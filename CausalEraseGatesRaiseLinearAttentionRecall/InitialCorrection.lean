/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.RepairBatch

/-!
# First repair matrix before truncation
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d m B D : ℕ} (main : Finset (Fin m)) (block : Fin m → Fin B)
    (C τ δ : ℝ)
local notation "J" => (fun a => Finset.filter (fun j => block j = a) main)
local notation "F" => (fun a b => Finset.filter (fun j => block j ∉ (insert a (singleton b : Finset (Fin B)))) main)

/-- G₁ before the Frobenius cutoff. The positive sum targets rivals and
the negative sum restores low own scores. In each term the test matrix
omits both relevant blocks, which coincide in the own case. -/
@[expose] noncomputable def initialCorrection (D : ℕ) (x : Sample r d m) :=
  (2:ℝ) • (∑ a, ∑ b, repairBatch (J b) (fun i => (J a).erase i.val)
    C τ (writesOn (F a b)) D x) -
  (2:ℝ) • (∑ a, repairBatch (J a) (fun i => {i.val})
    C δ (fun z => -writesOn (F a a) z) D x)

theorem initial_measurable [NeZero r] :
    Measurable (initialCorrection (r := r) (d := d) main block C τ δ D) := by
  unfold initialCorrection
  exact ((measurable_const (a := (2:ℝ))).smul (Finset.measurable_fun_sum _ fun a _ =>
    Finset.measurable_fun_sum _ fun b _ =>
      repair_batch_measurable _ _ _ _ _ (writes_continuous (r := r) (d := d) (m := m) _).measurable)).sub
    ((measurable_const (a := (2:ℝ))).smul (Finset.measurable_fun_sum _ fun a _ =>
      repair_batch_measurable _ _ _ _ _ (writes_continuous (r := r) (d := d) (m := m) _).measurable.neg))

theorem initial_local (x y : Sample r d m) (h : ∀ i ∈ main, x i = y i) :
    initialCorrection main block C τ δ D x = initialCorrection main block C τ δ D y := by
  unfold initialCorrection
  congr 2
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    exact repair_batch_local _ _ _ _ _ main (Finset.filter_subset _ _)
      (fun _ => (Finset.erase_subset _ _).trans (Finset.filter_subset _ _))
      x y h (omitted_local main _ (Finset.filter_subset _ _) x y h)
  refine Finset.sum_congr rfl fun a _ => ?_
  exact repair_batch_local _ _ _ _ _ main (Finset.filter_subset _ _)
    (fun i => Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp i.property).1)
    x y h (congrArg Neg.neg (omitted_local main _ (Finset.filter_subset _ _) x y h))

theorem initial_omission (a b : Fin B) : Disjoint (F a b) (J b) := by
  refine Finset.disjoint_left.mpr fun j hj hb => ?_
  exact (Finset.mem_filter.mp hj).2 (by simp [(Finset.mem_filter.mp hb).2])
end CausalEraseGatesRaiseLinearAttentionRecall
