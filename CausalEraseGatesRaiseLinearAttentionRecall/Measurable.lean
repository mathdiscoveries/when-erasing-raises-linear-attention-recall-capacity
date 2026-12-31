/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Probability
public import Mathlib.Data.Matrix.Basic

/-!
# Measurability of the final state and the strict recall event
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
variable {r d m : ℕ} {g : Schedule r d m} {b : Bool}

theorem key_coord (t : Fin m) (j : Fin d) :
    Measurable (fun ω : Sample r d m => (ω t).1.val j) := by
  apply Continuous.measurable
  fun_prop

theorem value_coord (t : Fin m) (i : Fin r) :
    Measurable (fun ω : Sample r d m => (ω t).2.val i) := by
  apply Continuous.measurable
  fun_prop

theorem gate_measurable (hg : Admissible b g) (t : Fin m) :
    Measurable (fun ω : Sample r d m => g t (fun i => ω i.val)) :=
  (hg t).1.comp (measurable_pi_iff.mpr fun i => measurable_pi_apply i.val)

theorem memory_measurable (hg : Admissible b g) (i : Fin r) (j : Fin d) :
    Measurable (fun ω => memory g ω i j) := by
  let update := fun (ω : Sample r d m) (S : Matrix (Fin r) (Fin d) ℝ) (t : Fin m) =>
    let k : Fin d → ℝ := (ω t).1.val
    let v : Fin r → ℝ := (ω t).2.val
    let a := g t (fun i => ω i.val)
    S * (1 - a.1 • vecMulVec k k) + a.2 • vecMulVec v k
  suffices ∀ l : List (Fin m), ∀ a c,
      Measurable (fun ω => l.foldl (update ω) 0 a c) from this (List.finRange m) i j
  intro l
  induction l using List.reverseRecOn with
  | nil => exact fun _ _ => measurable_const
  | append_singleton l t ih =>
    intro a c
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have step := gate_measurable hg t
    refine Measurable.add ?_ (step.snd.mul ((value_coord t a).mul (key_coord t c)))
    simp only [mul_apply]
    exact Finset.measurable_fun_sum _ fun k _ =>
      (ih a k).mul (measurable_const.sub (step.fst.mul ((key_coord t k).mul (key_coord t c))))

theorem score_measurable (hg : Admissible b g) (i j : Fin m) :
    Measurable (fun ω => dotProduct (ω j).2.val ((memory g ω).mulVec (ω i).1.val)) :=
  Finset.measurable_fun_sum Finset.univ fun a _ =>
    (value_coord j a).mul (Finset.measurable_fun_sum Finset.univ fun c _ =>
      (memory_measurable hg a c).mul (key_coord i c))

theorem perfect_measurable (hg : Admissible b g) :
    MeasurableSet {ω | Perfect g ω} := by
  simp only [Perfect, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_lt (score_measurable hg i j)
      (score_measurable hg i i)

end CausalEraseGatesRaiseLinearAttentionRecall
