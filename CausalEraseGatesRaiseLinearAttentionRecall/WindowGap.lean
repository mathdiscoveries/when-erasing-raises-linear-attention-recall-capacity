/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.OldGrowth

/-!
# A common positive crossing gap and a rounded projection dimension
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real



theorem window_gap {Q m η a F : ℝ} (hq : 1 < Q) (hm : 0 < m)
    (hu : m ≤ Q/log Q) (hη : 0 < η) (hη' : η ≤ 1/12) (ha : 0 < a) :
    let γ := √(η*a/(1+1/η))
    (γ*√(log Q/Q)*F)^2 ≤ a*F^2/m ∧
    (1+1/η)*(γ*√(log Q/Q)*F)^2 ≤ η*(a*F^2)/m := by
  have hl := log_pos hq
  have hq' : 0 < Q := by linarith
  have hb : 0 < 1+1/η := by positivity
  have h : log Q/Q ≤ 1/m := by
    rw [div_le_div_iff₀ hq' hm, one_mul, mul_comm]
    exact (le_div_iff₀ hl).mp hu
  dsimp only
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have he : η*a/(1+1/η) ≤ a := by
    rw [div_le_iff₀ hb, mul_comm a]
    exact mul_le_mul_of_nonneg_right (by linarith [show 0 < 1/η by positivity]) ha.le
  constructor
  · calc
      _ ≤ a*(1/m)*F^2 := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ (1+1/η)*(η*a/(1+1/η)*(1/m)*F^2) := by gcongr
      _ = _ := by field_simp

theorem window_rank {r d : ℕ} {κ : ℝ} (hk : κ ≤ 1)
    (hn : 2 ≤ κ*(min r d:ℕ)) :
    ∃ l : ℕ, l ≤ r ∧ (l:ℝ) ≤ κ*(min r d:ℕ) ∧ κ*(min r d:ℕ)/2 ≤ l := by
  let x := κ*(min r d:ℕ)
  have hu := Nat.floor_le (show 0 ≤ x by linarith)
  refine ⟨⌊x⌋₊, ?_, hu, ?_⟩
  · have hh : x ≤ (r:ℝ) := calc
      x ≤ (1:ℝ)*(min r d:ℕ) := by unfold x; gcongr
      _ ≤ _ := by rw [one_mul]; exact_mod_cast min_le_left r d
    exact_mod_cast hu.trans hh
  · change x/2 ≤ _
    linarith [Nat.lt_floor_add_one x]

end CausalEraseGatesRaiseLinearAttentionRecall
