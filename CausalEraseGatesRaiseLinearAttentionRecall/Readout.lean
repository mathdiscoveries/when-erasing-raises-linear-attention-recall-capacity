/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Probability
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Write-only readouts and small-load error events
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
variable {r d m : ℕ}

/-- Scalar gates act on the entire current history before the rank-one update. -/
theorem memory_write {g : Schedule r d m} (hg : Admissible false g) (ω : Sample r d m) :
    memory g ω = ∑ t, (g t (fun i => ω i.val)).2 •
      vecMulVec (ω t).2.val (ω t).1.val := by
  let f := fun t : Fin m => (g t (fun i => ω i.val)).2 •
      vecMulVec (ω t).2.val (ω t).1.val
  have hl (l : List (Fin m)) (S : Matrix (Fin r) (Fin d) ℝ) :
      l.foldl (fun s t => s + f t) S = S + (l.map f).sum := by
    induction l generalizing S with
    | nil => simp
    | cons t l ih => simp [ih, add_assoc]
  have z (t : Fin m) : (g t (fun i => ω i.val)).1 = 0 := ((hg t).2 _).2 rfl
  have u : (List.finRange m).toFinset = Finset.univ := by ext; simp
  simp only [memory, z, zero_smul, sub_zero, Matrix.mul_one]
  change (List.finRange m).foldl (fun s t => s + f t) 0 = ∑ t, f t
  rw [hl, zero_add, ← List.sum_toFinset f (List.nodup_finRange m), u]

theorem unit_dot {q : ℕ} (x : Direction q) : dotProduct x.val x.val = 1 := by
  rcases x with ⟨x,h⟩
  rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one] at h
  simpa [dotProduct, sq] using h

/-- The score expansion applies also to history-dependent real write strengths. -/
theorem write_score {g : Schedule r d m} (hg : Admissible false g) (ω : Sample r d m)
    (i j : Fin m) :
    dotProduct (ω j).2.val ((memory g ω).mulVec (ω i).1.val) =
      ∑ t, (g t (fun k => ω k.val)).2 *
        (dotProduct (ω j).2.val (ω t).2.val * dotProduct (ω t).1.val (ω i).1.val) := by
  rw [memory_write hg, sum_mulVec, dotProduct_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [smul_mulVec, dotProduct_smul, vecMulVec_mulVec]
  simp [dotProduct, Finset.sum_mul, mul_assoc]

/-- Isolate the queried item and its competitor before conditioning in Section 2. -/
theorem gap_expansion (ω : Sample r d m) {i j : Fin m} (hij : i ≠ j) :
    let S := memory (fun _ _ => (0,1)) ω
    dotProduct (ω i).2.val (S.mulVec (ω i).1.val) -
      dotProduct (ω j).2.val (S.mulVec (ω i).1.val) =
      (1 - dotProduct (ω i).2.val (ω j).2.val) *
      (1 - dotProduct (ω j).1.val (ω i).1.val) +
      ∑ t ∈ (Finset.univ.erase i).erase j,
        (dotProduct (ω i).2.val (ω t).2.val - dotProduct (ω j).2.val (ω t).2.val) *
        dotProduct (ω t).1.val (ω i).1.val := by
  have hg : Admissible false (r := r) (d := d) (m := m) (fun _ _ => (0,1)) :=
    fun _ => ⟨measurable_const, fun _ => ⟨⟨le_rfl,zero_le_one⟩,fun _ => rfl⟩⟩
  dsimp only
  rw [write_score hg, write_score hg, ← Finset.sum_sub_distrib,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ j⟩)]
  simp only [unit_dot, one_mul, mul_one, ← sub_mul, dotProduct_comm (ω j).2.val (ω i).2.val]
  ring

/-- The union bound uses all ordered pairs, with an empty event on the diagonal. -/
theorem pair_union (hr : 2 ≤ r) (hd : 2 ≤ d) (g : Schedule r d m)
    {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ i j : Fin m, i ≠ j →
      (sampleLaw r d m).real {ω | dotProduct (ω i).2.val ((memory g ω).mulVec (ω i).1.val) ≤
        dotProduct (ω j).2.val ((memory g ω).mulVec (ω i).1.val)} ≤ p) :
    1 - (m : ℝ)^2 * p ≤ recallProb g := by
  let _ : NeZero r := ⟨by omega⟩
  let _ : NeZero d := ⟨by omega⟩
  let _ := sampleLaw_probability r d m
  let E (ij : Fin m × Fin m) : Set (Sample r d m) :=
    {ω | ij.1 ≠ ij.2 ∧
      dotProduct (ω ij.1).2.val ((memory g ω).mulVec (ω ij.1).1.val) ≤
      dotProduct (ω ij.2).2.val ((memory g ω).mulVec (ω ij.1).1.val)}
  have he (ij) : (sampleLaw r d m).real (E ij) ≤ p := by
    by_cases e : ij.1 = ij.2
    · simpa [E,e] using hp
    · simpa [E,e] using h ij.1 ij.2 e
  have hb : (sampleLaw r d m).real (⋃ ij, E ij) ≤ (m : ℝ)^2 * p := by
    refine (measureReal_iUnion_fintype_le E).trans ?_
    simpa [sq] using (Finset.sum_le_sum (s := Finset.univ) (fun ij _ => he ij))
  have hu : {ω | Perfect g ω} ∪ (⋃ ij, E ij) = Set.univ := by
    ext ω
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases e : Perfect g ω
    · exact .inl e
    unfold Perfect at e
    push Not at e
    obtain ⟨i,j,hij,hle⟩ := e
    exact .inr ⟨(i,j),hij,le_of_not_gt hle⟩
  have ht := measureReal_union_le (μ := sampleLaw r d m) {ω | Perfect g ω} (⋃ ij, E ij)
  rw [hu, probReal_univ] at ht
  unfold recallProb
  linarith

end CausalEraseGatesRaiseLinearAttentionRecall
