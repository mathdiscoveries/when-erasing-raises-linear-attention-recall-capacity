/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Stage

/-!
# Recovering the uniform tests from the cumulative bounds
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d m : ℕ}
local notation "K" => (fun (x : Sample r d m) i => Subtype.val (Prod.fst (x i)))
local notation "V" => (fun (x : Sample r d m) i => Subtype.val (Prod.snd (x i)))
local notation "A" => (fun (M : Matrix (Fin r) (Fin d) ℝ) (x : Sample r d m) i =>
  Matrix.toEuclideanLin M (K x i))
local notation "B" => (fun (M : Matrix (Fin r) (Fin d) ℝ) (x : Sample r d m) i =>
  Matrix.toEuclideanLin (Matrix.transpose M) (V x i))
local notation "F" => (fun (M : Matrix (Fin r) (Fin d) ℝ) => Matrix.trace (Matrix.transpose M*M))
local notation "Y" => (fun (M : Matrix (Fin r) (Fin d) ℝ) (x : Sample r d m) i j =>
  inner ℝ (V x j) (A M x i))

variable {x : Sample r d m} {I P J : Finset (Fin m)}
  {M N : Matrix (Fin r) (Fin d) ℝ} {w v : Fin m → ℝ}
  {L u δ s : ℝ} {n : ℕ}

theorem stage_weight (h : StageBounds x I P M w L u δ n) (i : Fin m) :
    0 ≤ w i ∧ w i ≤ exp (log d/2-30000*u) := by
  by_cases hi : i ∈ I ∨ i ∉ P
  · rw [h.zero i hi]
    exact ⟨le_rfl,(exp_pos _).le⟩
  push Not at hi
  exact ⟨le_trans (by norm_num) (h.range i hi.2 hi.1).1,(h.range i hi.2 hi.1).2⟩

theorem stage_tests [NeZero r] [NeZero d]
    (hu : 10 ≤ u) (hd : 10000000*u ≤ log d) (hr : 10000000*u ≤ log r)
    (he : L = log r+log d) (hm : 0 < m) (hm' : log m ≤ L) (hm₀ : L-u ≤ log m)
    (ht : exp (-u) ≤ δ/100) (hδ : δ ≤ 1/2) (hs : 0 < s) (hs' : log s ≤ u)
    (hn : (n:ℝ)+1 ≤ exp u) (hi : I ⊆ P)
    (h : StageBounds x I P M w L u δ n)
    (hmain : ∀ i ∈ I,
        ‖A (writesOn I x) x i‖ ≤ √((m:ℝ)/d)+exp (log r/2-1000*u) ∧
        ∀ j ∈ I, i ≠ j →
          |⟪A (writesOn I x) x i,A (writesOn I x) x j⟫_ℝ| ≤ exp (log r-1000*u)) :
    StageTests x I P M w L u δ s := by
  have hu₁ : 1 ≤ u := by linarith
  have hn₁ : (n:ℝ) ≤ exp u := by linarith
  have hm₁ : 0 < (m:ℝ) := by positivity
  have hd₀ := NeZero.pos d
  have hr₀ := NeZero.pos r
  have hd₁ : 0 < (d:ℝ) := by positivity
  have hr₁ : 0 < (r:ℝ) := by positivity
  obtain ⟨a,b,c⟩ := stage_frobenius hu₁ ht hm₁ hm₀ hm' hn h.frob
  have ho := h.op.trans (stage_operator hu₁ hn₁)
  have hcol := fun i (hip : i ∈ P) =>
    stage_image hu₁ ht hδ hd₁ hm₁ hm₀ he (by positivity) hn (norm_nonneg _) (h.col i hip)
  have ht' : 10*((n:ℝ)+1) ≤ exp (5*u) := by
    calc
      _ ≤ exp u * exp u := mul_le_mul (by linarith [add_one_le_exp u]) hn
        (by positivity) (exp_pos _).le
      _ ≤ _ := by rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
  refine ⟨a,b,ho,stage_energy hu₁ ht hd hr he hm₁ hm₀ hs hs' b c ho,hcol,?_,?_,?_,?_,?_⟩
  · intro i hip
    exact stage_image hu₁ ht hδ hr₁ hm₁ hm₀ (he.trans (add_comm _ _))
      (by positivity) hn (norm_nonneg _) (h.row i hip)
  · intro i hii
    simpa only [h.zero i (Or.inl hii),zero_smul,sub_zero] using hcol i (hi hii)
  · intro i hii j hj hij
    exact (inner_movement (h.moved i hii) (h.moved j hj) (hmain i hii).1
      (hmain j hj).1 ((hmain i hii).2 j hj hij)).trans
      (stage_overlap hu₁ hn₁ hd₁ hm₁ (hm'.trans_eq he) (Nat.cast_nonneg n))
  · intro hdr i hip j hj hij
    have hz : (if i = j then w i else 0) = 0 := by
      rcases hij with hne|hii
      · exact ite_eq_right hne
      · simp [h.zero i (Or.inl hii)]
    exact (h.scores hdr i hip j hj).trans (by rw [hz,add_zero,mul_one]; exact ht')
  · intro hdr i hip
    simpa only [ite_true] using (h.scores hdr i hip i hip).trans
      (mul_le_mul_of_nonneg_right ht' (by simp; linarith [(stage_weight h i).1]))

end CausalEraseGatesRaiseLinearAttentionRecall
