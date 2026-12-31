/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.ListBounds

/-!
# Short lists after joint deletion of the selected competitors
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
variable {m r d : ℕ} [NeZero r] [NeZero d]

/-- On samples with controlled energies and score errors for every joint deletion,
bound the probability of a long row or column of a given score table. -/
theorem short_lists (main : Finset (Fin m)) (D : ℕ)
    (I : Fin m → Finset (Fin m) → Finset (Fin m))
    (hI : ∀ i J, Disjoint (I i J) J)
    (S : Sample r d m → Fin m → Fin m → ℝ)
    {a b C H E τ : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hc : 2*C*b ≤ (r:ℝ)*a^2) (hh : 2*H*b ≤ (d:ℝ)*a^2) (ht : a + E ≤ τ) :
    (sampleLaw r d m).real {x |
      (∀ i ∈ main, ∀ J ⊆ main, i ∉ J → J.card = D →
        let B := writesOn (I i J) x
        (∑ l, (B *ᵥ (x i).1.val) l ^ 2) ≤ C ∧
        (∑ l, (Bᵀ *ᵥ (x i).2.val) l ^ 2) ≤ H ∧
        ∀ j ∈ J, S x i j ≤ (x j).2.val ⬝ᵥ (B *ᵥ (x i).1.val) + E ∧
                 S x j i ≤ (x i).2.val ⬝ᵥ (B *ᵥ (x j).1.val) + E) ∧
      ¬ ((∀ i ∈ main, ((main.erase i).filter fun j => τ ≤ S x i j).card < D) ∧
         (∀ i ∈ main, ((main.erase i).filter fun j => τ ≤ S x j i).card < D))} ≤
      (m:ℝ) * ((m:ℝ)^D * (exp (-b)^D + exp (-b)^D)) := by
  let _ := sampleLaw_probability r d m
  refine (measureReal_mono ?_).trans (list_caps I D hI ha hb hc hh)
  rintro x ⟨h,hx⟩
  by_contra he
  apply hx
  constructor
  · apply few_large
    intro i hi J hJ hn hD hs
    obtain ⟨hk,_,hS⟩ := h i hi J hJ hn hD
    apply he
    refine ⟨i,J,hn,hD,Or.inl ⟨hk,?_⟩⟩
    intro j hj
    exact le_of_add_le_add_right (ht.trans ((hs j hj).trans (hS j hj).1))
  · apply few_large
    intro i hi J hJ hn hD hs
    obtain ⟨_,hv,hS⟩ := h i hi J hJ hn hD
    apply he
    refine ⟨i,J,hn,hD,Or.inr ⟨hv,?_⟩⟩
    intro j hj
    exact le_of_add_le_add_right (ht.trans ((hs j hj).trans (hS j hj).2))
end CausalEraseGatesRaiseLinearAttentionRecall
