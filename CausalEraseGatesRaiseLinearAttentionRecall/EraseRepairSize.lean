/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.EraseTotal

/-!
# Size of the effective symmetric repair
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d m : ℕ}
local notation "K" => (fun (x : Sample r d m) i => Subtype.val (Prod.fst (x i)))
local notation "V" => (fun (x : Sample r d m) i => Subtype.val (Prod.snd (x i)))
local notation "A" => (fun (M : Matrix (Fin r) (Fin d) ℝ) (x : Sample r d m) i =>
  Matrix.toEuclideanLin M (K x i))
local notation "B" => (fun (M : Matrix (Fin r) (Fin d) ℝ) (x : Sample r d m) i =>
  Matrix.toEuclideanLin (Matrix.transpose M) (V x i))
local notation "F" => (fun (M : Matrix (Fin r) (Fin d) ℝ) => Matrix.trace (Matrix.transpose M*M))
local notation "Y" => (fun (M : Matrix (Fin r) (Fin d) ℝ) (x : Sample r d m) i j =>
  inner ℝ (V x j) (A M x i))

variable {x : Sample r d m} {I P J : Finset (Fin m)}
  {M N : Matrix (Fin r) (Fin d) ℝ} {w v : Fin m → ℝ}
  {L u δ s : ℝ} {n : ℕ}

theorem erase_repair_size {η : ℝ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hu : 1 ≤ u) (he : L = log r + log d) (hd : 10000000*u ≤ log d)
    (hη : η ≤ exp (-14000000*u)) (hh : √((Hᵀ*H).trace) ≤ η)
    (ho : ‖M‖ ≤ exp (log r/2+10*u))
    (hb : ∀ j ∈ P, ‖B M x j‖ ≤ exp (log d/2+u)) :
    √(F (M*H)) ≤ exp (L/2-250000*u) ∧ ‖M*H‖ ≤ exp (L/2-100000*u) ∧
    ∀ j ∈ P, ‖B (M*H) x j‖ ≤ exp (log d/2-100000*u) := by
  have h := Real.sqrt_le_sqrt (op_trace M H)
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)] at h
  have hf : √(F (M*H)) ≤ exp (L/2-250000*u) := by
    refine h.trans ((mul_le_mul ho (hh.trans hη) (Real.sqrt_nonneg _) (exp_pos _).le).trans ?_)
    rw [← exp_add,exp_le_exp]
    linarith
  refine ⟨hf,(operator_by_trace _).trans (hf.trans (exp_le_exp.mpr (by linarith))),?_⟩
  intro j hj
  dsimp only
  rw [transpose_mul,euclidean_mul]
  have hp := (transpose_norm H).trans_le ((operator_by_trace H).trans (hh.trans hη))
  refine (l2_opNorm_mulVec Hᵀ ((Mᵀ).toEuclideanLin (x j).2.val)).trans
    ((mul_le_mul hp (hb j hj) (norm_nonneg _) (exp_pos _).le).trans ?_)
  rw [← exp_add,exp_le_exp]
  linarith

end CausalEraseGatesRaiseLinearAttentionRecall
