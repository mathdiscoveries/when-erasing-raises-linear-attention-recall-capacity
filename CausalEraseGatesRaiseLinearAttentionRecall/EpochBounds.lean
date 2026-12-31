/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Mode

/-!
# Size estimates for the first and last repair epochs
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


variable {Q δ c μ : ℝ} {m : ℕ}

theorem first_epoch (hQ : 1 < Q) (hc : 0 < c) (hL : 20*log Q ≤ Q^c)
    (hm : Q/(10*log Q) < m) (hu : (m:ℝ) ≤ Q) :
    2*Q^(1-9*c/8) ≤ (m:ℝ)*Q^(-c/8) ∧
    (⌈(m:ℝ)*Q^(-c/8)⌉₊ : ℝ) ≤ Q ∧
    (0 < 1-9*c/8 → (⌈(m:ℝ)*Q^(-c/8)⌉₊ : ℝ) ≤ 2*m*Q^(-c/8)) := by
  have h := log_pos hQ
  have hq : 0 < Q := by linarith
  rw [div_lt_iff₀ (by positivity)] at hm
  have hb : 2*Q^(1-c) ≤ (m:ℝ) := by
    rw [rpow_sub hq,rpow_one,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg m)]
  have ha : 2*Q^(1-9*c/8) ≤ (m:ℝ)*Q^(-c/8) := by
    convert mul_le_mul_of_nonneg_right hb (show 0 ≤ Q^(-c/8) by positivity) using 1
    rw [mul_assoc,← rpow_add hq,show 1-c + -c/8 = 1-9*c/8 by ring]
  refine ⟨ha,?_,?_⟩
  · have he : Q^(-c/8) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hQ.le (by linarith)
    have ht : ⌈(m:ℝ)*Q^(-c/8)⌉₊ ≤ m :=
      Nat.ceil_le.mpr (mul_le_of_le_one_right (by positivity) he)
    exact le_trans (by exact_mod_cast ht : (⌈(m:ℝ)*Q^(-c/8)⌉₊:ℝ) ≤ m) hu
  intro h'
  linarith [one_le_rpow hQ.le h'.le,
    Nat.ceil_lt_add_one (show 0 ≤ (m:ℝ)*Q^(-c/8) by positivity)]

theorem last_epoch (hQ : 1 < Q) (hδ : δ ∈ Set.Ioc (0:ℝ) (1/2))
    (hμ : 1 < μ) (hu : μ^2 ≤ Q) (hc : c ≤ 1/100) :
    1 ≤ ⌈μ*Q^(δ/6)⌉₊ ∧
    Q^((1:ℝ)/3)*(⌈μ*Q^(δ/6)⌉₊:ℝ) ≤ 2*Q^(1-9*c/8) := by
  have hq : 0 < Q := by linarith
  have hμ' : 0 < μ := by linarith
  have h := one_le_rpow hQ.le (show 0 ≤ δ/6 by linarith [hδ.1])
  have hm : μ ≤ Q^((1:ℝ)/2) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.le_sqrt hμ'.le hq.le).mpr hu
  have ht : (⌈μ*Q^(δ/6)⌉₊:ℝ) ≤ 2*μ*Q^(δ/6) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ μ*Q^(δ/6) by positivity),
      one_le_mul_of_one_le_of_one_le hμ.le h]
  refine ⟨Nat.one_le_ceil_iff.mpr (by positivity),?_⟩
  calc
    _ ≤ Q^((1:ℝ)/3)*(2*Q^((1:ℝ)/2)*Q^(δ/6)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact ht.trans (by gcongr)
    _ = 2*Q^((1:ℝ)/3+1/2+δ/6) := by rw [rpow_add hq,rpow_add hq]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hQ.le (by linarith [hδ.2])) (by norm_num)

end CausalEraseGatesRaiseLinearAttentionRecall
