/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.CrossingInputs
public import CausalEraseGatesRaiseLinearAttentionRecall.Mode

/-!
# Integer cutoffs for old items and the late window
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real



variable {Q δ B k σ : ℝ} {m w : ℕ}

theorem old_size (hQ : 1 < Q) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hB : 0 ≤ B) (hB' : B ≤ log Q)
    (hl : 6/δ ≤ Q/(3*log Q))
    (hm : m = ⌊(1+δ/2)*(Q/(2*log Q+B))⌋₊) :
    0 < m ∧ Q/(3*log Q) ≤ m ∧ (m:ℝ) ≤ Q/log Q ∧
    Q/m ≤ 3*log Q ∧ (1+δ/3)*(Q/m) ≤ 2*log Q+B := by
  have h := log_pos hQ
  have hq : 0 < Q := by linarith
  have ha : Q/(3*log Q) ≤ Q/(2*log Q+B) := by
    exact div_le_div_of_nonneg_left hq.le (by positivity) (by linarith)
  have hb : 6 ≤ Q/(2*log Q+B)*δ := (div_le_iff₀ hδ).mp (hl.trans ha)
  have hm' : (1+δ/3)*(Q/(2*log Q+B)) ≤ m := by
    rw [hm]
    linarith [Nat.lt_floor_add_one ((1+δ/2)*(Q/(2*log Q+B)))]
  have hg : Q/(3*log Q) ≤ m :=
    ha.trans ((le_mul_of_one_le_left (by positivity) (by linarith : 1 ≤ 1+δ/3)).trans hm')
  have hp : (0:ℝ) < m := lt_of_lt_of_le (by positivity) hg
  refine ⟨Nat.cast_pos.mp hp,hg,?_,?_,?_⟩
  · rw [hm]
    refine (Nat.floor_le (by positivity)).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div₀ (by positivity) (by nlinarith : (1+δ/2)*Q ≤ 2*Q)
      (by positivity) (by linarith : 2*log Q ≤ 2*log Q+B) |>.trans_eq (by ring)
  · rw [div_le_iff₀ hp,mul_comm]
    exact (div_le_iff₀ (by positivity)).mp hg
  rw [← mul_div_assoc,div_le_iff₀ hp,mul_comm (2*log Q+B)]
  rw [← mul_div_assoc] at hm'
  exact (div_le_iff₀ (by positivity)).mp hm'

theorem log_cutoffs (hQ : 1 < Q) (hδ' : δ ≤ 1)
    (hB : 0 ≤ B) (hm : Q/(3*log Q) ≤ m)
    (hw : w = ⌊Real.exp ((1/2-δ/16)*B)⌋₊)
    (hl : log (3*log Q) ≤ σ*log Q) (hl' : log 2 ≤ σ*log Q) :
    0 < w ∧ (1/2-δ/16)*B-σ*log Q ≤ log (w:ℝ) ∧ log Q-σ*log Q ≤ log (m:ℝ) := by
  have h := log_pos hQ
  have hq : 0 < Q := by linarith
  have hp : 0 < w := by
    rw [hw,Nat.floor_pos]
    exact Real.one_le_exp (mul_nonneg (by linarith) hB)
  refine ⟨hp,?_,?_⟩
  · have hh : Real.exp ((1/2-δ/16)*B) ≤ 2*w := by
      have hh' := Nat.lt_floor_add_one (Real.exp ((1/2-δ/16)*B))
      rw [← hw] at hh'
      linarith [show (1:ℝ) ≤ w by exact_mod_cast hp]
    have hh' := log_le_log (by positivity) hh
    rw [log_exp,log_mul (by norm_num) (by positivity)] at hh'
    linarith
  have hh := log_le_log (by positivity) hm
  rw [log_div (by positivity) (by positivity)] at hh
  linarith

end CausalEraseGatesRaiseLinearAttentionRecall
