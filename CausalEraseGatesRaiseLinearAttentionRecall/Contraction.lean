/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Readout
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Energy of ordered products of scalar erase factors
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix
variable {r d : ℕ}

/-- The energy lost at a step of Section 3.7 depends only on the erase rate and the current readout. -/
theorem erase_energy (M : Matrix (Fin r) (Fin d) ℝ) (k : Direction d) (b : ℝ) :
    let X := 1 - b • vecMulVec k.val k.val
    ((M*X)ᵀ * (M*X)).trace = (Mᵀ*M).trace -
      b*(2-b)*dotProduct (M.mulVec k.val) (M.mulVec k.val) := by
  intro X
  have hx : X*Xᵀ = 1 - (b*(2-b)) • vecMulVec k.val k.val := by
    unfold X
    rw [transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
      vecMulVec_mul_vecMulVec, unit_dot, one_smul, smul_smul]
    ext i j
    simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  rw [trace_mul_comm, transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc M X, hx,
    Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, mul_vecMulVec,
    Matrix.sub_mul, Matrix.smul_mul, vecMulVec_mul, vecMul_transpose, trace_sub, trace_smul,
    trace_vecMulVec, smul_eq_mul, trace_mul_comm M]

/-- Control each prefix before estimating the random increments in (3.12). -/
theorem prefix_energy {ι : Type*} (M : Matrix (Fin r) (Fin d) ℝ)
    (k : ι → Direction d) (b : ι → ℝ) (l : List ι) (hb : ∀ t ∈ l, b t ∈ Set.Icc (0:ℝ) 1) :
    let P := (l.map fun t => 1 - b t • vecMulVec (k t).val (k t).val).prod
    ((M*P)ᵀ * (M*P)).trace ≤ (Mᵀ*M).trace := by
  induction l generalizing M with
  | nil => simp
  | cons t l ih =>
    have ht := hb t (by simp)
    simp only [List.map_cons, List.prod_cons, ← Matrix.mul_assoc M]
    refine (ih _ (fun i hi => hb i (List.mem_cons_of_mem _ hi))).trans ?_
    rw [erase_energy]
    apply sub_le_self
    refine mul_nonneg (mul_nonneg ht.1 (by linarith [ht.2])) ?_
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

end CausalEraseGatesRaiseLinearAttentionRecall
