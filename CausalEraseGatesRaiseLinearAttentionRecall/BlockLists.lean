/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.ShortLists

/-!
# From the scores for pairs of blocks to simultaneous list lengths
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
variable {m r d B D : ℕ}

/-- Compare the score after removing a pair of blocks with the score after
removing those and possibly others, via the original uncut matrix. -/
theorem score_transfer (main U V : Finset (Fin m)) (hu : U ⊆ main) (hv : V ⊆ main)
    (x : Sample r d m) (i j : Fin m) {E : ℝ}
    (h₁ : |(x j).2.val ⬝ᵥ (writesOn (main \ U) x *ᵥ (x i).1.val)| ≤ E)
    (h₂ : |(x j).2.val ⬝ᵥ (writesOn (main \ V) x *ᵥ (x i).1.val)| ≤ E) :
    (x j).2.val ⬝ᵥ (writesOn U x *ᵥ (x i).1.val) ≤
      (x j).2.val ⬝ᵥ (writesOn V x *ᵥ (x i).1.val) + 2*E := by
  rw [← writes_diff hu,sub_mulVec,dotProduct_sub] at h₁
  rw [← writes_diff hv,sub_mulVec,dotProduct_sub] at h₂
  linarith [(abs_le.mp h₁).1,(abs_le.mp h₂).2]

/-- Apply the two list tests using the blocks of the centre and all D neighbours.
The exceptional event includes the energy and deletion-error conditions. -/
theorem block_lists [NeZero r] [NeZero d] (main : Finset (Fin m)) (block : Fin m → Fin B)
    (hD : 1 ≤ D) {a b C H E τ : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hc : 2*C*b ≤ (r:ℝ)*a^2) (hh : 2*H*b ≤ (d:ℝ)*a^2) (ht : a + 2*E ≤ τ) :
    let keep := fun A : Finset (Fin B) => main.filter fun k => block k ∉ A
    let S := fun (x : Sample r d m) (i j : Fin m) =>
      (x j).2.val ⬝ᵥ (writesOn (keep {block i,block j}) x *ᵥ (x i).1.val)
    (sampleLaw r d m).real {x |
      (∀ A : Finset (Fin B), A.card ≤ D + 1 → ∀ i ∈ main, block i ∈ A →
        let M := writesOn (keep A) x
        (∑ l, (M *ᵥ (x i).1.val) l ^ 2) ≤ C ∧
        (∑ l, (Mᵀ *ᵥ (x i).2.val) l ^ 2) ≤ H ∧
        ∀ j ∈ main, block j ∈ A → i ≠ j →
          |(x j).2.val ⬝ᵥ (writesOn (main \ keep A) x *ᵥ (x i).1.val)| ≤ E) ∧
      ¬ ((∀ i ∈ main, ((main.erase i).filter fun j => τ ≤ S x i j).card < D) ∧
         (∀ i ∈ main, ((main.erase i).filter fun j => τ ≤ S x j i).card < D))} ≤
      (m:ℝ) * ((m:ℝ)^D * (exp (-b)^D + exp (-b)^D)) := by
  intro keep S
  let _ := sampleLaw_probability r d m
  let I := fun (i : Fin m) (J : Finset (Fin m)) => keep ((insert i J).image block)
  have hI (i J) : Disjoint (I i J) J := by
    apply Finset.disjoint_left.mpr
    intro j hk hj
    exact (Finset.mem_filter.mp hk).2 (Finset.mem_image_of_mem block (Finset.mem_insert_of_mem hj))
  refine (measureReal_mono ?_).trans (short_lists main D I hI S ha hb hc hh ht)
  rintro x ⟨h,hx⟩
  refine ⟨?_,hx⟩
  intro i hi J hJ hn hj
  let A := (insert i J).image block
  have hA : A.card ≤ D + 1 := Finset.card_image_le.trans
    ((Finset.card_insert_le _ _).trans (by rw [hj]))
  have hbi : block i ∈ A := Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)
  obtain ⟨hk,hv,_⟩ := h A hA i hi hbi
  refine ⟨hk,hv,?_⟩
  intro j hj'
  have hbj : block j ∈ A := Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hj')
  have hne : i ≠ j := by rintro rfl; contradiction
  have step (k l : Fin m) (hk : k ∈ main) (hl : l ∈ main) (bk : block k ∈ A)
      (bl : block l ∈ A) (hne : k ≠ l) :
      S x k l ≤ (x l).2.val ⬝ᵥ (writesOn (keep A) x *ᵥ (x k).1.val) + 2*E := by
    have hp : ({block k,block l} : Finset _).card ≤ D+1 :=
      (Finset.card_insert_le _ _).trans (by simpa using hD)
    apply score_transfer main _ _ (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    · exact (h _ hp k hk (by simp)).2.2 l hl (by simp) hne
    · exact (h _ hA k hk bk).2.2 l hl bl hne
  exact ⟨step i j hi (hJ hj') hbi hbj hne,step j i (hJ hj') hi hbj hbi hne.symm⟩
end CausalEraseGatesRaiseLinearAttentionRecall
