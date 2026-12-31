/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.RepairCut
public import CausalEraseGatesRaiseLinearAttentionRecall.InitialCorrection

/-!
# Adjoining a write repair to an admissible prefix
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
variable {r d m B D : ℕ} {erase : Bool} {g : Schedule r d m}
  {p l : List (Fin m)} (hg : Admissible erase g)
  (hpl : ∀ i ∈ l, ∀ j ∈ p, j < i)

include hpl in
theorem prefix_unchanged (x y : Sample r d m) (h : ∀ i ∉ l, y i = x i) :
    advance g p y 0 = advance g p x 0 :=
  advance_local g p y _ x fun i hi j hj => h j fun hj' =>
    (hpl j hj' i hi).not_ge hj

include hg hpl in
theorem extend_write (hl : l.Nodup)
    (F : Sample r d m → Matrix (Fin r) (Fin d) ℝ)
    (hm : Measurable F)
    (hf : ∀ i ∈ l, ∀ x y, (∀ j, j < i → x j = y j) → F x = F y)
    (Γ c q : ℝ) :
    let G := fun x => repairCut Γ (F x)
    let w := fun x i => c - q*((x i).2.val ⬝ᵥ (G x *ᵥ (x i).1.val))
    ∃ f : Schedule r d m, Admissible erase f ∧ (∀ i ∈ p, f i = g i) ∧
      (∀ i ∈ l, ∀ x, f i (fun j => x j.val) = (0,w x i)) ∧
      ∀ x, advance f (p ++ l) x 0 = advance g p x 0 +
        ∑ i ∈ l.toFinset, w x i • vecMulVec (x i).2.val (x i).1.val := by
  intro G w
  obtain ⟨a,ha,hw,hu⟩ := write_schedule l erase G (cut_measurable hm)
    (fun i hi x y h => congrArg (repairCut Γ) (hf i hi x y h)) c q hl
  obtain ⟨f,hf',hp,he,hs⟩ := advance_join g p hg l a ha
    (fun i hi hi' => lt_irrefl i (hpl i hi i hi'))
  refine ⟨f,hf',hp,fun i hi x => ?_,fun x => ?_⟩
  · rw [he i hi]; exact hw i hi x
  rw [hs,hu]

include hpl in
theorem initial_history (block : Fin m → Fin B) (C τ δ : ℝ)
    (i : Fin m) (hi : i ∈ l) (x y : Sample r d m) (h : ∀ j, j < i → x j = y j) :
    initialCorrection p.toFinset block C τ δ D x =
      initialCorrection p.toFinset block C τ δ D y :=
  initial_local _ _ _ _ _ x y fun j hj => h j (hpl i hi j (List.mem_toFinset.mp hj))

include hpl in
theorem past_history {a : List (Fin m)} (ha : a ⊆ p)
    (i : Fin m) (hi : i ∈ l) (x y : Sample r d m) (h : ∀ j, j < i → x j = y j) :
    advance g a x 0 = advance g a y 0 :=
  advance_local g a x _ y fun t ht j hj => h j (hj.trans_lt (hpl i hi t (ha ht)))

include hpl in
theorem later_history {a : List (Fin m)} (ha : a ⊆ p)
    {I J : Finset (Fin m)} (hI : I ⊆ p.toFinset) (hJ : J ⊆ p.toFinset)
    (C τ : ℝ) (i : Fin m) (hi : i ∈ l) (x y : Sample r d m)
    (h : ∀ j, j < i → x j = y j) :
    let S := fun z => advance g a z 0
    (2:ℝ) • repairBatch J (fun _ => I) C τ S D x =
      (2:ℝ) • repairBatch J (fun _ => I) C τ S D y := by
  intro S
  exact congrArg ((2:ℝ) • ·) (repair_batch_local J (fun _ => I) C τ S p.toFinset hJ
    (fun _ => hI) x y (fun j hj => h j (hpl i hi j (List.mem_toFinset.mp hj)))
    (past_history hpl ha i hi x y h))

end CausalEraseGatesRaiseLinearAttentionRecall
