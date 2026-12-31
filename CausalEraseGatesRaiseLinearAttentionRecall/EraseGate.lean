/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.GateTail

/-!
# Control of the raw quadratic gate and clipping in an erase epoch
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
variable {d : ℕ}

theorem trace_frobenius (D : Matrix (Fin d) (Fin d) ℝ) :
    |D.trace| ≤ √d * √((Dᵀ*D).trace) := by
  have hc : D.trace^2 ≤ (d:ℝ)*∑ i, D i i ^ 2 := by
    simpa [trace] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin d => (1:ℝ))
      (fun i => D i i)
  have hh : (∑ i, D i i ^ 2) ≤ (Dᵀ*D).trace := by
    simp only [trace,diag_apply,mul_apply,transpose_apply,← sq]
    exact Finset.sum_le_sum fun i _ => Finset.single_le_sum
      (f := fun j => D j i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (hc.trans (mul_le_mul_of_nonneg_left hh (by positivity)))

variable [NeZero d]

/-- Section 3.7, (3.12). Take s = L³ and a = η/T after bounding the matrix root. -/
theorem erase_range (D : Matrix (Fin d) (Fin d) ℝ) (hD : Dᵀ = D) {s a β : ℝ}
    (hs : 8 ≤ s) (ha : 0 ≤ a) (hf : √((Dᵀ*D).trace) ≤ 2*a)
    (hβ : β = s^2*d*a) :
    let K := (β/d) • (1 : Matrix (Fin d) (Fin d) ℝ) + D
    (spherical d).real {x |
      β/2 < |(d:ℝ)*(d+2)/2*(x.val ⬝ᵥ (K *ᵥ x.val)) - (d:ℝ)/2*K.trace - β|}
      ≤ 4 * Real.exp (-s/4) := by
  apply erase_deviation D hD s β (β/2)
  have hd : 1 ≤ (d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have ht := (trace_frobenius D).trans (mul_le_mul ((Real.sqrt_le_iff).mpr ⟨show 0 ≤ (d:ℝ) by positivity,by nlinarith⟩) hf
    (by positivity) (by positivity))
  have hs0 : 0 ≤ s := by linarith
  have hm : ((d:ℝ)+2)/2*(s*√((Dᵀ*D).trace)) ≤ (3*(d:ℝ)/2)*(s*(2*a)) :=
    mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hf hs0) (by positivity) (by positivity)
  rw [hβ]
  have hc : 2 + 3*s ≤ s^2/2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ (d:ℝ)*a by positivity)]

/-- Outside the exceptional set the erase coefficient is unchanged. -/
theorem no_clipping {β b : ℝ} (h : |b-β| ≤ β/2) (hu : 2*β ≤ 1) :
    0 ≤ b ∧ b ≤ 2*β ∧ (if b ∈ Set.Icc (0:ℝ) 1 then b else 0) = b := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  have hp : 0 ≤ b := by linarith
  have hq : b ≤ 2*β := by linarith
  exact ⟨hp,hq,ite_eq_left (show b ∈ Set.Icc (0:ℝ) 1 from ⟨hp,hq.trans hu⟩)⟩

end CausalEraseGatesRaiseLinearAttentionRecall
