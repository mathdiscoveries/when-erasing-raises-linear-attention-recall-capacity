/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.MatrixRoot
public import CausalEraseGatesRaiseLinearAttentionRecall.Clipping

/-!
# The deterministic mean factor and the symmetric remainder used in erasure
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix
variable {d T : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ} {η β : ℝ}

/-- Section 3.7, the inputs to the clipped expectation estimate. -/
theorem erase_residual (hH : H.IsHermitian) (hf : √((Hᵀ*H).trace) ≤ η) (hu : η ≤ 1/2)
    (hT : 0 < T) (hb : β ∈ Set.Icc (0:ℝ) 1) :
    let A := (1-β/d) • cfc (fun x : ℝ => (1-x)^((1:ℝ)/T)) H
    let D := (1-A) - (β/d) • (1 : Matrix (Fin d) (Fin d) ℝ)
    Dᵀ = D ∧ √((Dᵀ*D).trace) ≤ 2*(η/T) ∧ A^T = (1-β/d)^T • (1-H) := by
  have hd : 1 ≤ (d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have ht : 1 ≤ (T:ℝ) := by exact_mod_cast hT
  have hp : 1/(T:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity,div_le_self zero_le_one ht⟩
  have ha : |1-β/d| ≤ 1 := by
    have hh := (div_le_self hb.1 hd).trans hb.2
    have hl := div_nonneg hb.1 (Nat.cast_nonneg d)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨hs,hb'⟩ := root_correction hH (hf.trans hu) hp ha
  intro A D
  have he : D = (1-β/d) • (1 - cfc (fun x : ℝ => (1-x)^((1:ℝ)/T)) H) := by
    unfold D A
    rw [smul_sub,sub_smul,one_smul,sub_right_comm,sub_smul,one_smul]
  rw [he]
  exact ⟨hs,hb'.trans ((mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 2*(1/(T:ℝ)))).trans_eq
    (by ring)),full_power hH (hf.trans hu) _ hT⟩

/-- A partial epoch loses at most the first-order shrinkage of the entire epoch. -/
theorem ideal_shrinkage (hb : β ∈ Set.Icc (0:ℝ) 1) {q : ℕ} (hq : q ≤ T) :
    1-β*T/d ≤ (1-β/d)^q ∧ (1-β/d)^q ≤ 1 := by
  have hd : 1 ≤ (d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hh := (div_le_self hb.1 hd).trans hb.2
  have hl := div_nonneg hb.1 (Nat.cast_nonneg d)
  refine ⟨?_,pow_le_one₀ (by linarith) (by linarith)⟩
  have he := one_add_mul_le_pow (show -2 ≤ -(β/d) by linarith) q
  rw [← sub_eq_add_neg] at he
  refine le_trans ?_ he
  have hn := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq) hl
  rw [show β*T/d = T*(β/d) by ring]
  linarith

end CausalEraseGatesRaiseLinearAttentionRecall
