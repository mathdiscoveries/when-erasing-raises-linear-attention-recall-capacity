/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.BlockUnionBound
public import CausalEraseGatesRaiseLinearAttentionRecall.EnergyAll

/-!
# Uniform hypotheses for the list tests
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
variable {m r d B D : ℕ}

/-- Combine the two exceptional sets needed for joint deletion.
The rule for retaining writes depends only on the removed blocks. -/
theorem block_ready [NeZero r] [NeZero d] (main : Finset (Fin m)) (block : Fin m → Fin B)
    {p q C H E : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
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
    (sampleLaw r d m).real {x |
      ¬ ∀ A : Finset (Fin B), A.card ≤ D + 1 → ∀ i ∈ main, block i ∈ A →
        let M := writesOn (keep A) x
        (∑ l, (M *ᵥ (x i).1.val) l ^ 2) ≤ C ∧
        (∑ l, (Mᵀ *ᵥ (x i).2.val) l ^ 2) ≤ H ∧
        ∀ j ∈ main, block j ∈ A → i ≠ j →
          |(x j).2.val ⬝ᵥ (writesOn (main \ keep A) x *ᵥ (x i).1.val)| ≤ E} ≤
      (((D+1:ℕ):ℝ)+1) * (((B:ℝ)+1)^(D+1) * (p+q)) := by
  intro keep
  let _ := sampleLaw_probability r d m
  apply block_union_bound _ _ _ (by positivity)
  intro A ha
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add (henergy (keep A)) (herr A ha)))
  intro x hx
  simp only [Set.mem_union,Set.mem_ofPred_eq]
  by_contra! hn
  apply hx
  intro i hi hbi
  have hf (j : Fin m) (hj : block j ∈ A) : j ∉ keep A :=
    fun e => (Finset.mem_filter.mp e).2 hj
  obtain ⟨hk,hv⟩ := hn.1 i (hf i hbi)
  exact ⟨hk,hv,fun j hj hbj => hn.2 i (Finset.mem_sdiff.mpr ⟨hi,hf i hbi⟩)
    j (Finset.mem_sdiff.mpr ⟨hj,hf j hbj⟩)⟩
end CausalEraseGatesRaiseLinearAttentionRecall
