/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Gates
public import CausalEraseGatesRaiseLinearAttentionRecall.WritesOn

/-!
# Schedules on consecutive parts of a sample
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
variable {r d m : ℕ} (g : Schedule r d m) (l : List (Fin m))
  (x : Sample r d m) (S : Matrix (Fin r) (Fin d) ℝ)

/-- Run the updates of a schedule in the order of a list of sample
indices, beginning at the supplied matrix. -/
@[expose] noncomputable def advance : Matrix (Fin r) (Fin d) ℝ :=
  l.foldl (fun M t =>
    let a := g t (fun i => x i.val)
    M * (1 - a.1 • vecMulVec (x t).1.val (x t).1.val) +
      a.2 • vecMulVec (x t).2.val (x t).1.val) S

theorem advance_memory : advance g (List.finRange m) x 0 = memory g x := rfl

theorem advance_append (q : List (Fin m)) :
    advance g (l ++ q) x S = advance g q x (advance g l x S) := by
  unfold advance
  rw [List.foldl_append]

theorem advance_congr (h : Schedule r d m)
    (he : ∀ i ∈ l, g i (fun j => x j.val) = h i (fun j => x j.val)) :
    advance g l x S = advance h l x S := by
  induction l generalizing S with
  | nil => rfl
  | cons i l ih =>
    simp only [advance,List.foldl_cons,he i (by simp)]
    exact ih _ (fun j hj => he j (List.mem_cons_of_mem _ hj))

theorem advance_local (y : Sample r d m)
    (he : ∀ i ∈ l, ∀ j ≤ i, x j = y j) :
    advance g l x S = advance g l y S := by
  induction l generalizing S with
  | nil => rfl
  | cons i l ih =>
    have hi := he i (by simp)
    have h : (fun j : Set.Iic i => x j.val) = (fun j => y j.val) :=
      funext fun j => hi j.val j.property
    simp only [advance,List.foldl_cons,hi i le_rfl,h]
    exact ih _ (fun j hj => he j (List.mem_cons_of_mem _ hj))

theorem advance_measurable {erase : Bool} (hg : Admissible erase g)
    (M : Sample r d m → Matrix (Fin r) (Fin d) ℝ) (hm : Measurable M) :
    Measurable fun y => advance g l y (M y) := by
  induction l using List.reverseRecOn with
  | nil => exact hm
  | append_singleton l t ih =>
    simp only [advance_append]
    refine Measurable.of_eval_matrix _ fun i j => ?_
    have step := gate_measurable hg t
    refine Measurable.add ?_ (step.snd.mul ((value_coord t i).mul (key_coord t j)))
    simp only [mul_apply]
    exact Finset.measurable_fun_sum _ fun k _ =>
      ih.eval_matrix.mul (measurable_const.sub (step.fst.mul ((key_coord t k).mul (key_coord t j))))

/-- Combining schedules on disjoint lists preserves the already constructed prefix. -/
theorem advance_join {erase : Bool} (hg : Admissible erase g)
    (q : List (Fin m)) (h : Schedule r d m) (hh : Admissible erase h)
    (hd : ∀ i ∈ q, i ∉ l) :
    ∃ f : Schedule r d m, Admissible erase f ∧
      (∀ i ∈ l, f i = g i) ∧ (∀ i ∈ q, f i = h i) ∧
      ∀ x S, advance f (l ++ q) x S = advance h q x (advance g l x S) := by
  let f : Schedule r d m := fun i => if i ∈ l then g i else h i
  have hl (i) (hi : i ∈ l) : f i = g i := ite_eq_left hi
  have hq (i) (hi : i ∈ q) : f i = h i := ite_eq_right (hd i hi)
  refine ⟨f,?_,hl,hq,fun x S => ?_⟩
  · intro i
    by_cases hi : i ∈ l
    · rw [hl i hi]; exact hg i
    rw [show f i = h i from ite_eq_right hi]; exact hh i
  rw [advance_append,advance_congr f l x S g (fun i hi => by rw [hl i hi])]
  exact advance_congr f q x _ h (fun i hi => by rw [hq i hi])
end CausalEraseGatesRaiseLinearAttentionRecall
