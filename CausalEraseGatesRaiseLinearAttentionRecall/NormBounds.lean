/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.IdealGate
public import CausalEraseGatesRaiseLinearAttentionRecall.Dynamics
public import Mathlib.Analysis.Matrix.Normed

/-!
# Frobenius bounds on the random prefix and the ideal suffix in (3.12)
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix
open scoped Matrix.Norms.Frobenius
variable {r d : ℕ}

theorem frobenius_trace (M : Matrix (Fin r) (Fin d) ℝ) :
    ‖M‖ = √((Mᵀ*M).trace) := by
  rw [frobenius_norm_def, Real.sqrt_eq_rpow, Finset.sum_comm]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, trace, diag_apply,
    mul_apply, transpose_apply, ← sq]

/-- Convert the clipping bias to the norm used to control the entire product. -/
theorem entry_envelope {D : Matrix (Fin d) (Fin d) ℝ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i j, |D i j| ≤ a) : ‖D‖ ≤ (d:ℝ)*a := by
  rw [frobenius_trace, ← Real.sqrt_sq (by positivity : 0 ≤ (d:ℝ)*a)]
  apply Real.sqrt_le_sqrt
  simp only [trace,diag_apply,mul_apply,transpose_apply]
  calc
    _ ≤ ∑ _ : Fin d, ∑ _ : Fin d, a^2 := by
      refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
      simpa [sq] using pow_le_pow_left₀ (abs_nonneg _) (h i j) 2
    _ = _ := by simp; ring

theorem prefix_norm {ι : Type*} (M : Matrix (Fin r) (Fin d) ℝ)
    (k : ι → Direction d) (b : ι → ℝ) (l : List ι) (hb : ∀ t ∈ l, b t ∈ Set.Icc (0:ℝ) 1) :
    ‖M * (l.map fun t => 1 - b t • vecMulVec (k t).val (k t).val).prod‖ ≤ ‖M‖ := by
  rw [frobenius_trace,frobenius_trace M]
  exact Real.sqrt_le_sqrt (prefix_energy M k b l hb)

/-- A uniform bound for right multiplication by each partial ideal power. -/
theorem suffix_norm [NeZero d] (M : Matrix (Fin r) (Fin d) ℝ)
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) (hf : √((Hᵀ*H).trace) ≤ 1/2)
    {β : ℝ} (hb : β ∈ Set.Icc (0:ℝ) 1) {T q : ℕ} (hT : 0 < T) (hq : q ≤ T) :
    let A := (1-β/d) • cfc (fun x : ℝ => (1-x)^((1:ℝ)/T)) H
    ‖M * A^q‖ ≤ 2*‖M‖ := by
  let C := cfc (fun x : ℝ => (1-x)^((q:ℝ)/T)) H
  have hp : (q:ℝ)/T ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast hq)⟩
  have hd : 1 ≤ (d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have ha : ‖(1-β/d)^q‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg
      (sub_nonneg.mpr ((div_le_self hb.1 hd).trans hb.2)) _)]
    exact (ideal_shrinkage hb hq).2
  have hc : ‖1-C‖ ≤ 1 := by
    rw [frobenius_trace]
    have h := (root_correction hH hf hp (a := 1) (by norm_num)).2
    rw [one_smul] at h
    exact h.trans ((mul_le_mul (by linarith [hp.2] : 2*((q:ℝ)/T) ≤ 2) hf
      (Real.sqrt_nonneg _) (by norm_num)).trans_eq (by norm_num))
  dsimp only
  rw [partial_power hH hf, Matrix.mul_smul, norm_smul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ha).trans ?_
  change ‖M*C‖ ≤ _
  have he : M*C = M - M*(1-C) := by rw [Matrix.mul_sub,Matrix.mul_one,sub_sub_cancel]
  rw [he,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl ((frobenius_norm_mul M _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hc)))

end CausalEraseGatesRaiseLinearAttentionRecall
