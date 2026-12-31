/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.StageScore
public import CausalEraseGatesRaiseLinearAttentionRecall.NormBounds

/-!
# Propagation of the memory bounds across one repair batch
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix

open scoped Matrix.Norms.Frobenius in
theorem root_motion {r d : ℕ} (N M : Matrix (Fin r) (Fin d) ℝ) :
    |√((Nᵀ*N).trace)-√((Mᵀ*M).trace)| ≤ √(((N-M)ᵀ*(N-M)).trace) := by
  simp only [← frobenius_trace]
  exact abs_norm_sub_norm_le _ _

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

theorem stage_increment {a b : ℝ} (hu : 1 ≤ u)
    (ha : a ≤ b+((n:ℝ)+1)*exp (L/2-1000*u)) :
    a+exp (L/2-10000*u) ≤ b+(((n+1:ℕ):ℝ)+1)*exp (L/2-1000*u) := by
  push_cast
  linarith [exp_le_exp.mpr (by linarith : L/2-10000*u ≤ L/2-1000*u)]

theorem stage_next [NeZero r] (hu : 1 ≤ u) (hs : 0 < s) (hs' : log s ≤ u)
    (h : StageBounds x I P M w L u δ n) (ht : StageTests x I P M w L u δ s)
    (hI : I ⊆ P) (hj : Disjoint P J)
    (hc : ∀ i j, i ≠ j → |⟪V x i,V x j⟫_ℝ| ≤ √(s/r))
    (hnew : ∀ i ∈ J, ‖A M x i‖^2 ≤ (1+δ/200)*m/d ∧ ‖B M x i‖^2 ≤ (1+δ/200)*m/r)
    (hfr : ∀ i j,
        (i ∈ J → (j ∈ J ∨ ‖B M x j‖^2 ≤ (1+δ/100)*m/r) → |Y M x i j| ≤ 1.5) ∧
        (i ∉ J → j ∈ J → ‖A M x i-w i • V x i‖^2 ≤ (1+δ/100)*m/d →
          |Y M x i j| ≤ 1.5 + |w i| * |⟪V x j,V x i⟫_ℝ|))
    {ρ : Fin m → Fin m → ℝ}
    (hb : BatchChange x P J M N w v ρ L u) (hρ : ∀ i j, |ρ i j| ≤ 2) :
    StageBounds x I (P ∪ J) N (w+v) L u δ (n+1) := by
  have hj' := Finset.disjoint_left.mp hj
  refine ⟨?_,?_,?_,?_,?_,?_,?_,stage_scores hu hs hs' h ht hc hfr hb hρ⟩
  · intro i hi
    rcases hi with hi|hi
    · simp [h.zero i (Or.inl hi),hb.zero i (hj' (hI hi))]
    · simp only [Finset.mem_union,not_or] at hi
      simp [h.zero i (Or.inr hi.1),hb.zero i hi.2]
  · intro i hi he
    rcases Finset.mem_union.mp hi with hp|hj₀
    · simpa only [Pi.add_apply,hb.zero i (hj' hp),add_zero] using h.range i hp he
    · rw [Pi.add_apply,h.zero i (Or.inr (fun hp => hj' hp hj₀)),zero_add]
      exact hb.range i hj₀
  · refine (abs_sub_le _ (√(F M)) _).trans ((add_le_add
      ((root_motion N M).trans hb.frob) h.frob).trans ?_)
    push_cast
    linarith only [exp_le_exp.mpr (by linarith : L/2-10000*u ≤ L/2-1000*u)]
  · refine hb.op.trans ?_
    push_cast
    linarith only [h.op]
  · intro i hi
    rw [Pi.add_apply,add_smul,show A N x i - (w i • V x i + v i • V x i) =
      A M x i-w i • V x i+(A N x i-A M x i-v i • V x i) by abel]
    refine (norm_add_le _ _).trans ((add_le_add le_rfl (hb.col i hi)).trans
      (stage_increment hu ?_))
    rcases Finset.mem_union.mp hi with hp|hj₀
    · exact h.col i hp
    · rw [h.zero i (Or.inr (fun hp => hj' hp hj₀)),zero_smul,sub_zero]
      exact (le_sqrt_of_sq_le (hnew i hj₀).1).trans (le_add_of_nonneg_right (by positivity))
  · intro i hi
    refine (hb.row i hi).trans (stage_increment hu ?_)
    rcases Finset.mem_union.mp hi with hp|hj₀
    · exact h.row i hp
    · exact (le_sqrt_of_sq_le (hnew i hj₀).2).trans (le_add_of_nonneg_right (by positivity))
  · intro i hi
    have hh := hb.col i (Finset.mem_union_left J (hI hi))
    rw [hb.zero i (hj' (hI hi)),zero_smul,sub_zero] at hh
    refine (norm_sub_le_norm_sub_add_norm_sub _ (A M x i) _).trans
      ((add_le_add hh (h.moved i hi)).trans_eq ?_)
    push_cast
    ring

end CausalEraseGatesRaiseLinearAttentionRecall
