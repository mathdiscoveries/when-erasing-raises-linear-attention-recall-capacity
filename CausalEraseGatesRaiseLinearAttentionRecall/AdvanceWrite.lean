/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Advance

/-!
# Implementation of unit writes and write repairs on a prefix
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
variable {r d m : ℕ} (l : List (Fin m)) (erase : Bool)

theorem advance_writes (g : Schedule r d m) (x : Sample r d m)
    (M : Matrix (Fin r) (Fin d) ℝ) (w : Fin m → ℝ)
    (hl : l.Nodup) (hw : ∀ i ∈ l, g i (fun j => x j.val) = (0,w i)) :
    advance g l x M = M + ∑ i ∈ l.toFinset, w i • vecMulVec (x i).2.val (x i).1.val := by
  induction l generalizing M with
  | nil => simp [advance]
  | cons t l ih =>
    obtain ⟨ht,hn⟩ := List.nodup_cons.mp hl
    have he := hw t (by simp)
    simp only [advance,List.foldl_cons,he,zero_smul,sub_zero,Matrix.mul_one,
      List.toFinset_cons,Finset.sum_insert (show t ∉ l.toFinset by simpa using ht),← add_assoc]
    exact ih _ hn (fun i hi => hw i (List.mem_cons_of_mem _ hi))

theorem advance_main (hl : l.Nodup) :
    ∃ g : Schedule r d m, Admissible erase g ∧
      ∀ x, advance g l x 0 = writesOn l.toFinset x := by
  refine ⟨fun _ _ => (0,1),fun _ => ⟨measurable_const,fun _ =>
    ⟨⟨le_rfl,zero_le_one⟩,fun _ => rfl⟩⟩,fun x => ?_⟩
  rw [advance_writes l _ x _ (fun _ => 1) hl (fun _ _ => rfl)]
  simp [writesOn]

/-- A measurable design on the full sample that depends only on the pairs
strictly before each listed time can be implemented on the prefixes at those
times by repeating the last pair beyond the prefix. -/
theorem prefix_design {p : ℕ} (M : Sample r d m → Matrix (Fin p) (Fin d) ℝ)
    (hm : Measurable M)
    (hfix : ∀ i ∈ l, ∀ x y, (∀ j, j < i → x j = y j) → M x = M y) :
    ∃ F : (i : Fin m) → (Set.Iic i → Direction d × Direction r) → Matrix (Fin p) (Fin d) ℝ,
      (∀ i a b, Measurable fun x => F i x a b) ∧ ∀ i ∈ l, ∀ x, F i (fun j => x j.val) = M x := by
  let extend := fun (i : Fin m) (x : Set.Iic i → Direction d × Direction r) =>
    fun j => x ⟨min j i,Set.mem_Iic.mpr (min_le_right j i)⟩
  refine ⟨fun i x => M (extend i x),fun i a b => ?_,fun i hi x => ?_⟩
  · have he : Measurable (extend i) := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
    exact (hm.comp he).eval_matrix
  exact hfix i hi _ _ fun j hj => congrArg x (min_eq_left hj.le)

theorem write_schedule (G : Sample r d m → Matrix (Fin r) (Fin d) ℝ)
    (hm : Measurable G)
    (hfix : ∀ i ∈ l, ∀ x y, (∀ j, j < i → x j = y j) → G x = G y)
    (c q : ℝ) (hl : l.Nodup) :
    let w := fun x i => c - q*((x i).2.val ⬝ᵥ (G x *ᵥ (x i).1.val))
    ∃ g : Schedule r d m, Admissible erase g ∧
      (∀ i ∈ l, ∀ x, g i (fun j => x j.val) = (0,w x i)) ∧
      ∀ x M, advance g l x M = M +
        ∑ i ∈ l.toFinset, w x i • vecMulVec (x i).2.val (x i).1.val := by
  intro w
  obtain ⟨F,hF,hF'⟩ := prefix_design l G hm hfix
  have hg := repair_gates erase (fun _ => true) (fun _ => false)
    (fun _ => c-4) (fun _ => q) F (fun _ _ => 0) hF (fun _ _ _ => measurable_const)
  refine ⟨_,hg,?_⟩
  suffices ∀ i ∈ l, ∀ x : Sample r d m, (0,4+(c-4)-q*((x i).2.val ⬝ᵥ
      (F i (fun j => x j.val) *ᵥ (x i).1.val))) = ((0:ℝ),w x i) by
    simp only [Bool.false_eq_true,and_false,ite_false,ite_true]
    exact ⟨this,fun x M => advance_writes l _ x M (w x) hl (fun i hi => this i hi x)⟩
  intro i hi x
  rw [hF' i hi x,add_sub_cancel]
end CausalEraseGatesRaiseLinearAttentionRecall
