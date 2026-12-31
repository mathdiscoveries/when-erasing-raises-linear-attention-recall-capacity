/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.BlockLists
public import CausalEraseGatesRaiseLinearAttentionRecall.BlockReady
public import CausalEraseGatesRaiseLinearAttentionRecall.OmittedPairs

/-!
# Simultaneous control of the pair scores and both danger lists
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
variable {m r d B D : ℕ}

/-- Joint short-list and score bounds in terms of the single-deletion tail estimates. -/
theorem main_lists [NeZero r] [NeZero d] (main : Finset (Fin m)) (block : Fin m → Fin B)
    (hD : 1 ≤ D) {a b C H E τ : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hc : 2*C*b ≤ (r:ℝ)*a^2) (hh : 2*H*b ≤ (d:ℝ)*a^2) (ht : a + 2*E ≤ τ)
    {A L Z : ℝ} (hA : 0 < A) (hL : 40*L ≤ (d:ℝ)*A^2) (hZ : A*√H ≤ Z)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (henergy : ∀ I : Finset (Fin m),
      (sampleLaw r d m).real {x | ¬ ∀ i, i ∉ I →
        let M := writesOn I x
        (∑ l, (M *ᵥ (x i).1.val) l ^ 2) ≤ C ∧
        (∑ l, (Mᵀ *ᵥ (x i).2.val) l ^ 2) ≤ H} ≤ p)
    (herr : ∀ A : Finset (Fin B), A.card ≤ D + 1 →
      let J := main \ (main.filter fun k => block k ∉ A)
      (sampleLaw r d m).real {x | ¬ ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
        |(x j).2.val ⬝ᵥ (writesOn J x *ᵥ (x i).1.val)| ≤ E} ≤ q) :
    let keep := fun A : Finset (Fin B) => main.filter fun k => block k ∉ A
    let S := fun (x : Sample r d m) (i j : Fin m) =>
      (x j).2.val ⬝ᵥ (writesOn (keep {block i,block j}) x *ᵥ (x i).1.val)
    (sampleLaw r d m).real {x | ¬ (
      (∀ i ∈ main, ((main.erase i).filter fun j => τ ≤ S x i j).card < D) ∧
      (∀ i ∈ main, ((main.erase i).filter fun j => τ ≤ S x j i).card < D) ∧
      (∀ i ∈ main, ∀ j ∈ main, |S x i j| ≤ Z ∧
        (∑ l, (writesOn (keep {block i,block j}) x *ᵥ (x i).1.val) l ^ 2) ≤ C))} ≤
      (((D+1:ℕ):ℝ)+1) * (((B:ℝ)+1)^(D+1) * (p+q)) +
      ((m:ℝ) * ((m:ℝ)^D * (exp (-b)^D + exp (-b)^D)) +
        (m:ℝ) * (m * (2 * exp (-(20*L))))) := by
  intro keep S
  let _ := sampleLaw_probability r d m
  have h₁ := block_ready main block hp hq henergy herr
  have h₂ := block_lists main block hD ha hb hc hh ht
  have h₃ := deleted_scores (r := r) main (fun i j => keep {block i,block j})
    (fun i _ j _ e => (Finset.mem_filter.mp e).2 (by simp)) hA hL hZ
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add h₁ ((measureReal_union_le _ _).trans (add_le_add h₂ h₃))))
  intro x hx
  simp only [Set.mem_union,Set.mem_ofPred_eq]
  by_contra he
  have hr := not_not.mp (not_or.mp he).1
  obtain ⟨hl,hz⟩ := not_or.mp (not_or.mp he).2
  obtain ⟨hrow,hcol⟩ := not_not.mp (fun hbad => hl ⟨hr,hbad⟩)
  apply hx
  refine ⟨hrow,hcol,?_⟩
  intro i hi j hj
  have hcard : ({block i,block j} : Finset _).card ≤ D+1 :=
    (Finset.card_insert_le _ _).trans (by simpa using hD)
  exact ⟨not_not.mp hz i hi j hj (hr _ hcard j hj (by simp)).2.1,
    (hr _ hcard i hi (by simp)).1⟩
end CausalEraseGatesRaiseLinearAttentionRecall
