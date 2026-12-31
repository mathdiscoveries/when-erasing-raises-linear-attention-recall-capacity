/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.AdvanceWrite

/-!
# Implementation of clipped quadratic erase gates on an epoch
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
variable {r d m : ℕ} (l : List (Fin m))

theorem advance_erase (g : Schedule r d m) (x : Sample r d m)
    (M : Matrix (Fin r) (Fin d) ℝ) (b : Fin m → ℝ)
    (hb : ∀ i ∈ l, g i (fun j => x j.val) = (b i,4)) :
    advance g l x M = l.foldl (fun S i =>
      S * (1 - b i • vecMulVec (x i).1.val (x i).1.val) +
      (4:ℝ) • vecMulVec (x i).2.val (x i).1.val) M := by
  induction l generalizing M with
  | nil => rfl
  | cons i l ih =>
    simp only [advance,List.foldl_cons,hb i (by simp)]
    exact ih _ (fun j hj => hb j (List.mem_cons_of_mem _ hj))

theorem erase_schedule (K : Sample r d m → Matrix (Fin d) (Fin d) ℝ)
    (hm : Measurable K)
    (hfix : ∀ i ∈ l, ∀ x y, (∀ j, j < i → x j = y j) → K x = K y) :
    let f := fun (x : Sample r d m) i =>
      (d:ℝ)*(d+2)/2*((x i).1.val ⬝ᵥ (K x *ᵥ (x i).1.val)) - (d:ℝ)/2*(K x).trace
    let b := fun x i => if f x i ∈ Set.Icc (0:ℝ) 1 then f x i else 0
    ∃ g : Schedule r d m, Admissible true g ∧
      (∀ i ∈ l, ∀ x, g i (fun j => x j.val) = (b x i,4)) ∧
      ∀ x M, advance g l x M = l.foldl (fun S i =>
        S * (1 - b x i • vecMulVec (x i).1.val (x i).1.val) +
        (4:ℝ) • vecMulVec (x i).2.val (x i).1.val) M := by
  intro f b
  obtain ⟨F,hF,hF'⟩ := prefix_design l K hm hfix
  have hg := repair_gates (r := r) true (fun _ => true) (fun _ => true)
    (fun _ => 0) (fun _ => 0) (fun _ _ => 0) F (fun _ _ _ => measurable_const) hF
  refine ⟨_,hg,?_⟩
  constructor
  · intro i hi x
    simp only [and_self,ite_true,hF' i hi x]
    rfl
  intro x M
  refine advance_erase l _ x M (b x) fun i hi => ?_
  simp only [and_self,ite_true,hF' i hi x]
  rfl
end CausalEraseGatesRaiseLinearAttentionRecall
