/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.RepairCapBudget

/-!
# Energy margins throughout the repair epochs
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


variable {L u δ m d r n s B X : ℝ}

/-- Moving from half to all of the slack pays for all subsequent
column or row increments. -/
theorem stage_square (hu : 1 ≤ u) (ht : exp (-u) ≤ δ/100)
    (hδ : δ ≤ 1/2) (hB : 0 < B) (hB' : X-u ≤ log B)
    (hn : n ≤ exp u) :
    (√((1+δ/200)*B) + max n 0 * exp (X/2-1000*u))^2 ≤ (1+δ/100)*B := by
  have hδ' : 0 < δ := by linarith [exp_pos (-u)]
  have hn' := max_le hn (exp_pos u).le
  have h : exp u * exp (X/2-1000*u) ≤ exp (-u)/20 * √B := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    simp (disch := positivity) only [log_mul,log_div,log_sqrt,log_exp]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 20)]
  have h' := (mul_le_mul_of_nonneg_right hn' (exp_pos _).le).trans h
  have ha : √((1+δ/200)*B) ≤ 2*√B := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by positivity),mul_pow,sq_sqrt hB.le]
    gcongr
    linarith
  have hb : 0 ≤ max n 0 * exp (X/2-1000*u) :=
    mul_nonneg (le_max_right _ _) (exp_pos _).le
  have hc : max n 0 * exp (X/2-1000*u) ≤ √B :=
    h'.trans (mul_le_of_le_one_left (by positivity) (by linarith))
  have hd := mul_le_mul h' (show 2*√((1+δ/200)*B)+max n 0 * exp (X/2-1000*u) ≤
      5*√B by linarith) (by positivity) (by positivity)
  rw [show exp (-u)/20 * √B * (5*√B) = exp (-u)/4*B by
    rw [show exp (-u)/20 * √B * (5*√B) = exp (-u)/4*(√B)^2 by ring,sq_sqrt hB.le]] at hd
  rw [add_sq,sq_sqrt (by positivity)]
  linarith [mul_le_mul_of_nonneg_right ht hB.le,show 0 ≤ δ*B by positivity]

theorem stage_image (hu : 1 ≤ u) (ht : exp (-u) ≤ δ/100)
    (hδ : δ ≤ 1/2) (hd : 0 < d) (hm : 0 < m) (hm' : L-u ≤ log m)
    (he : L = log r+log d) (hn : 0 ≤ n) (hn' : n ≤ exp u)
    (hx : 0 ≤ X) (hx' : X ≤ √((1+δ/200)*m/d)+n*exp (log r/2-1000*u)) :
    X^2 ≤ (1+δ/100)*m/d := by
  have h := stage_square (X := log r) hu ht hδ (div_pos hm hd)
    (by rw [log_div hm.ne' hd.ne']; linarith) hn'
  rw [max_eq_left hn,← mul_div_assoc,← mul_div_assoc] at h
  exact (pow_le_pow_left₀ hx hx' 2).trans h

/-- The Frobenius interval also gives the lower energy required
for projection after omission. -/
theorem stage_frobenius {F : ℝ} (hu : 1 ≤ u) (ht : exp (-u) ≤ δ/100)
    (hm : 0 < m) (hm' : L-u ≤ log m) (hm'' : log m ≤ L)
    (hn : n ≤ exp u) (hf : |√F - √m| ≤ n*exp (L/2-1000*u)) :
    exp (L/2-2*u) ≤ √F ∧ √F ≤ exp (L/2+u) ∧ F ≤ (1+δ/400)*m := by
  have h1 : exp (L/2-2*u)+exp u*exp (L/2-1000*u) ≤ √m := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_sqrt hm.le]
    apply log_pair_budget (by positivity) (by positivity)
    · rw [log_exp]; linarith
    rw [log_mul (by positivity) (by positivity),log_exp,log_exp]; linarith
  have h2 : √m+exp u*exp (L/2-1000*u) ≤ exp (L/2+u) := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_exp]
    apply log_pair_budget (by positivity) (by positivity)
    · rw [log_sqrt hm.le]; linarith
    rw [log_mul (by positivity) (by positivity),log_exp,log_exp]; linarith
  have h3 := abs_le.mp (hf.trans (mul_le_mul_of_nonneg_right hn (exp_pos _).le))
  have h4 : exp u*exp (L/2-1000*u) ≤ exp (-u)/20*√m := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    simp (disch := positivity) only [log_mul,log_div,log_sqrt,log_exp]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 20)]
  have h5 : √F ≤ 2*√m := by linarith [exp_pos (L/2-2*u)]
  have h6 := mul_le_mul (show √F-√m ≤ exp (-u)/20*√m by linarith)
    (show √F+√m ≤ 3*√m by linarith) (by positivity) (by positivity)
  rw [mul_comm (√F-√m),← sq_sub_sq,sq_sqrt hm.le,show exp (-u)/20*√m*(3*√m) = 3*exp (-u)/20*m by
    rw [show exp (-u)/20*√m*(3*√m) = 3*exp (-u)/20*(√m)^2 by ring,sq_sqrt hm.le]] at h6
  refine ⟨by linarith,by linarith,?_⟩
  have h7 := mul_le_mul_of_nonneg_right ht hm.le
  have h8 : F ≤ (√F)^2 := by
    by_cases hh : 0 ≤ F
    · rw [sq_sqrt hh]
    exact le_trans (le_of_not_ge hh) (sq_nonneg _)
  linarith [mul_pos (exp_pos (-u)) hm]
end CausalEraseGatesRaiseLinearAttentionRecall
