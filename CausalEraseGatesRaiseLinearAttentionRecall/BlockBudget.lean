/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.MainBudget

/-!
# Deletion errors and enumeration cost of the blocks
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


variable {m B D : ℕ} {L d r A R s u δ : ℝ}

theorem deleted_size_budget (hu : 1 ≤ u) (hL : 10000000*u ≤ L)
    (hm : 0 < m) (hm' : log m ≤ L) (hb : 0 < B) (hb' : 62500*u ≤ log B)
    (hD : log (D+1:ℕ) ≤ u) :
    (((D+1)*(m/B+1) : ℕ):ℝ) ≤ exp (L-60000*u) := by
  have hh : ((m/B:ℕ):ℝ) ≤ (m:ℝ)/B := by
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast Nat.div_mul_le_self m B
  rw [Nat.cast_mul,Nat.cast_add (m/B),Nat.cast_one]
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add_left hh 1) (by positivity)) ?_
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_exp]
  have h₁ : log ((m:ℝ)/B+1) ≤ L-61000*u := by
    apply log_pair_budget (by positivity) (by positivity)
    · rw [log_div (by positivity) (by positivity)]; linarith
    · rw [log_one]; linarith
  linarith

theorem deleted_error_budget (hu : 1 ≤ u)
    (hr : 10000000*u ≤ log r) (hd : 10000000*u ≤ log d) (he : L = log r+log d)
    (hr₀ : 0 < r) (hs : 0 < s) (hs' : log s ≤ u)
    (ha : 0 < A) (ha' : log A ≤ u-log d/2) (hz : 0 < R) (hz' : log R ≤ u-log r/2) :
    let N := exp (L-60000*u)
    let a := exp (L/2+10*u)
    A + R + A * √(s * (N + a*s) / r) ≤ exp (-20000*u) := by
  intro N a
  have hn : 0 < N := exp_pos _
  have hp : 0 < a := exp_pos _
  have h₁ : log (N+a*s) ≤ L-59000*u := by
    apply log_pair_budget hn (by positivity)
    · unfold N; rw [log_exp]; linarith
    · unfold a; rw [log_mul (by positivity) hs.ne',log_exp]; linarith
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_exp]
  repeat' apply log_pair_budget (by positivity) (by positivity)
  all_goals try simp (disch := positivity) only [log_mul,log_div,log_sqrt]
  all_goals linarith

theorem block_enumeration_budget (hu : 1 ≤ u) (hL : 10000000*u ≤ L)
    (hb : 0 < B) (hb' : log B ≤ 62501*u) (hD : log (D+1:ℕ) ≤ u)
    (hδ : 0 < δ) (hδ' : 200000000*u ≤ δ*L) (hD' : ((D+1:ℕ):ℝ)*δ ≤ 22) :
    log (((D+1:ℕ):ℝ)+1) ≤ L ∧ log (((B:ℝ)+1)^(D+1)) ≤ L := by
  have h₁ : log ((B:ℝ)+1) ≤ 62502*u :=
    log_pair_budget (by positivity) (by positivity) (by linarith) (by rw [log_one]; linarith)
  refine ⟨log_pair_budget (by positivity) (by positivity) (by linarith)
    (by rw [log_one]; linarith),?_⟩
  rw [log_pow]
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity : (0:ℝ) ≤ (D+1:ℕ))).trans ?_
  apply le_of_mul_le_mul_right _ hδ
  linarith [mul_le_mul_of_nonneg_right hD' (show 0 ≤ u by linarith)]
end CausalEraseGatesRaiseLinearAttentionRecall
