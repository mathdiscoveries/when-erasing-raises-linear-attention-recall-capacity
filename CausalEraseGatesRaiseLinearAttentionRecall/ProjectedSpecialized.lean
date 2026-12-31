/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.OmissionBudget
public import CausalEraseGatesRaiseLinearAttentionRecall.ProjectedIncoherence

/-!
# Projected incoherence on the erase scales
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


theorem omission_failure_budget {L s m t : ℝ} (hL : 1 ≤ L) (hs : 10000*L ≤ s)
    (hm : 0 < m) (hm' : log m ≤ L) (ht : t ≤ m) :
    t * (4 * exp (-s/4) + m*(2*exp (-(s/2)) + 2*exp (-(s/2)))) ≤ exp (-50*L) := by
  refine le_trans (mul_le_mul_of_nonneg_right ht (by positivity)) ?_
  have h₂ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have h₄ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  rw [← two_mul]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_exp,log_mul hm.ne' (by positivity),add_comm,← le_sub_iff_add_le]
  apply log_pair_budget (by positivity) (by positivity) <;>
    simp (disch := positivity) only [log_mul,log_exp] <;> linarith

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d m : ℕ} [NeZero r] [NeZero d] (J : Finset (Fin m))
    (S : Sample r d m → Matrix (Fin r) (Fin d) ℝ)
    (M : Fin m → Sample r d m → Matrix (Fin r) (Fin d) ℝ)
    (k : Fin m → Sample r d m → EuclideanSpace ℝ (Fin d))
    (w : Fin m → Sample r d m → ℝ)
    {s A L u W : ℝ}
local notation "V" => (fun (x : Sample r d m) i => Subtype.val (Prod.snd (x i)))
local notation "U" => (fun (x : Sample r d m) i => Matrix.toEuclideanLin (Matrix.transpose (S x)) (V x i))
local notation "F" => (fun (x : Sample r d m) => Matrix.trace (Matrix.transpose (S x)*S x))

set_option maxHeartbeats 800000 in
/-- Section 3.7, (3.10) for a batch J. The matrix after omission may
depend on the omitted key in the contraction case A ≥ 1. Energy,
weight and coherence tests on the full sample are premises inside the event. -/
theorem projected_specialized
    (hm : ∀ j ∈ J, Measurable (M j))
    (hf : ∀ j ∈ J, ∀ x y, (x j).1 = (y j).1 → (∀ i, i ≠ j → x i = y i) → M j x = M j y)
    (hk : ∀ j ∈ J, ∀ x, ‖k j x‖ ≤ 1)
    (hmode : ∀ j ∈ J, 1 ≤ A ∨ ((∀ x, k j x = (x j).1.val) ∧
      ∀ x y, (∀ i, i ≠ j → x i = y i) → M j x = M j y))
    (hu : 1 ≤ u) (hd : 10000000*u ≤ log d) (hr : log d ≤ log r)
    (he : L = log r+log d) (hm₀ : 0 < m) (hm' : log m ≤ L)
    (hs : 10000*L ≤ s) (hs' : log s ≤ u)
    (hw : 0 < W) (hw' : log W ≤ log d/2-30000*u)
    (ha : 0 < A) (ha' : log W + log A ≤ 4*u) (hb : s ≤ (d:ℝ)*A^2) :
    let a := exp (log d-20*u)
    let l₀ := exp (L/2-2*u)
    let N := exp (L/2+u)
    let H := exp (log r/2+10*u)
    let C := exp (log d/2+u)
    let B := √(s/r)
    (sampleLaw r d m).real {x | ¬ ∀ j ∈ J,
      S x = M j x + w j x • vecMulVec (V x j).ofLp (k j x).ofLp →
      |w j x| ≤ W → l₀ ≤ √(F x) → √(F x) ≤ N → ‖S x‖ ≤ H →
      a ≤ ‖U x j‖^2 ∧ ∀ l, l ≠ j → ‖U x j‖ ≤ C → ‖U x l‖ ≤ C →
        |⟪V x j,V x l⟫_ℝ| ≤ B →
        |⟪U x j,U x l⟫_ℝ| ≤ exp (log d/2+30*u)} ≤ exp (-50*L) := by
  let _ := sampleLaw_probability r d m
  intro a l₀ N H C B
  have rp := NeZero.pos r
  have hl : 1 ≤ L := by linarith
  have hs₀ : 0 < s := by linarith
  have hv := projection_budget (d := (r:ℝ)) (by positivity) hs₀ hs' hl hs
  obtain ⟨h₁,h₂⟩ := omitted_energy_budget hu hd hr he (by positivity) hs₀ hs' hw hw'
  have h₃ := omitted_overlap_budget hu hd hr hw hw' ha ha' hv.1 hv.2.1
  have ht : (J.card:ℝ) ≤ m := by exact_mod_cast J.card_le_univ.trans_eq (Fintype.card_fin m)
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((projected_incoherence J S M k w (C := C) (R := B) (b := s/2)
      hm hf hk hmode hs₀.le ha (by linarith) hv.1 (by linarith [hv.2.2.1]) h₁ h₂).trans
      (omission_failure_budget hl hs (by positivity) hm' ht))
  intro x hx hh
  apply hx
  intro j hj h hW hL hN hH
  obtain ⟨h₄,h₅⟩ := hh j hj h hW hL hN hH
  exact ⟨h₄,fun l hne h₆ h₇ h₈ => (h₅ l hne h₆ h₇ h₈).trans h₃⟩
end CausalEraseGatesRaiseLinearAttentionRecall
