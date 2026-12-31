/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.ReadoutTail

/-!
# Bounds on the largest late write and on negative late writes under strict recall
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real



variable {N n : ℕ} {A R c W U G τ E : ℝ}

theorem write_control (hA : 0 ≤ A) (hW : 0 ≤ W) (hU : 0 ≤ U)
    (hG : 1 ≤ G) (hτ : 0 ≤ τ) (hτ' : τ*G ≤ 1/20)
    (hr' : ((N-n:ℕ):ℝ)*R ≤ τ) (ha' : ((N-n:ℕ):ℝ)*A*c ≤ τ)
    (he : E = ((N-n:ℕ):ℝ)*(A*(W*R+c*(2*(U+A*W)))))
    (h : A*W < G*(2*U+2*E)) :
    0 < U ∧ A*W ≤ 4*G*U ∧ E ≤ 14*τ*G*U ∧ 2*(U+A*W)+E ≤ 11*G*U := by
  have hg : 0 < G := by linarith
  have hh : A*W ≥ 0 := by positivity
  have he' : E ≤ τ*(2*U+3*(A*W)) := by
    calc
      E = ((N-n:ℕ):ℝ)*R*(A*W) + ((N-n:ℕ):ℝ)*A*c*(2*(U+A*W)) := by rw [he]; ring
      _ ≤ τ*(A*W)+τ*(2*(U+A*W)) := by gcongr
      _ = _ := by ring
  have hgu : U ≤ G*U := le_mul_of_one_le_left hU hG
  have h₁ : G*E ≤ 1/20*(2*U+3*(A*W)) := by
    calc
      _ ≤ G*(τ*(2*U+3*(A*W))) := by gcongr
      _ = τ*G*(2*U+3*(A*W)) := by ring
      _ ≤ _ := by gcongr
  have h₂ : A*W < 4*G*U := by linarith
  have h₃ : E ≤ 14*τ*G*U := by
    refine he'.trans ?_
    rw [show 14*τ*G*U = τ*(14*G*U) by ring]
    apply mul_le_mul_of_nonneg_left _ hτ
    linarith
  refine ⟨lt_of_le_of_ne hU ?_,h₂.le,h₃,?_⟩
  · intro h0
    rw [← h0,mul_zero] at h₂
    exact hh.not_gt h₂
  · linarith [mul_le_mul_of_nonneg_right hτ' hU]

/-- The late diagonal must beat an old value at the same key. -/
theorem negative_write {w y z v D : ℝ} (hD : 0 ≤ D)
    (hv : |v| ≤ 1/2) (hy : |y-w| ≤ D) (hz : |z-w*v| ≤ D) (h : z < y) :
    -(4*D) ≤ w := by
  by_cases hw : w < 0
  · have hh := mul_le_mul_of_nonpos_left (abs_le.mp hv).2 hw.le
    linarith [(abs_le.mp hy).2,(abs_le.mp hz).1]
  · linarith

theorem persistence_loss {w K y z y₀ z₀ : ℝ}
    (hG : 1 ≤ G) (hU : 0 ≤ U)
    (hk : K ∈ Set.Icc 0 τ) (hw : -(4*(11*G*U)) ≤ w)
    (he : E ≤ 14*τ*G*U) (hy : |y-y₀| ≤ E) (hz : |z-z₀-K*w| ≤ E) :
    z₀-y₀-72*τ*G*U ≤ z-y := by
  have hg : 0 < G := by linarith
  have hkw := mul_le_mul_of_nonneg_left hw hk.1
  have hku := mul_le_mul_of_nonneg_right hk.2 (by positivity : 0 ≤ 4*(11*G*U))
  linarith [(abs_le.mp hy).2,(abs_le.mp hz).1]

end CausalEraseGatesRaiseLinearAttentionRecall
