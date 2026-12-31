/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.EraseGate

/-!
# Uniform deterministic bounds for the gate and unit coordinates
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix
variable {r d : ℕ}

theorem unit_coord (x : Direction d) (i : Fin d) : |x.val i| ≤ 1 := by
  have hs : ∑ j, (x.val j)^2 = 1 := by simpa [dotProduct,sq] using unit_dot x
  have h := (Finset.single_le_sum (f := fun j => (x.val j)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq hs
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

/-- The deterministic counterpart of the bilinear tail, used on exceptional samples. -/
theorem unit_bilinear (K : Matrix (Fin r) (Fin d) ℝ) (x : Direction d) (y : Direction r) :
    |y.val ⬝ᵥ (K *ᵥ x.val)| ≤ √((Kᵀ*K).trace) := by
  have hx : ∑ j, (x.val j)^2 = 1 := by simpa [dotProduct,sq] using unit_dot x
  have hy : ∑ i, (y.val i)^2 = 1 := by simpa [dotProduct,sq] using unit_dot y
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y.val (K *ᵥ x.val)
  rw [hy,one_mul] at h
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  refine h.trans ?_
  simp only [trace,diag_apply,mul_apply,transpose_apply,← sq]
  rw [Finset.sum_comm (f := fun j i => K i j ^ 2)]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (K i) x.val
  rw [hx,mul_one] at hi
  exact hi

theorem raw_envelope (K : Matrix (Fin d) (Fin d) ℝ) (x : Direction d) (i j : Fin d) :
    ‖((d:ℝ)*(d+2)/2*(x.val ⬝ᵥ (K *ᵥ x.val)) - (d:ℝ)/2*K.trace) * x.val i * x.val j‖ ≤
      ((d:ℝ)*(d+2)/2 + (d:ℝ)/2*√d)*√((Kᵀ*K).trace) := by
  rw [Real.norm_eq_abs,abs_mul,abs_mul]
  refine (mul_le_of_le_one_right (by positivity) (unit_coord x j)).trans ?_
  refine (mul_le_of_le_one_right (by positivity) (unit_coord x i)).trans ?_
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (d:ℝ)*(d+2)/2),
    abs_of_nonneg (by positivity : 0 ≤ (d:ℝ)/2),add_mul,mul_assoc ((d:ℝ)/2)]
  exact add_le_add (mul_le_mul_of_nonneg_left (unit_bilinear K x x) (by positivity))
    (mul_le_mul_of_nonneg_left (trace_frobenius K) (by positivity))

end CausalEraseGatesRaiseLinearAttentionRecall
