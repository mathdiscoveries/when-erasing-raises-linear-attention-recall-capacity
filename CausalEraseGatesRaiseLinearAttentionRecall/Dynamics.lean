/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Products
public import CausalEraseGatesRaiseLinearAttentionRecall.Normalization

/-!
# Propagation of the write terms over an erase epoch
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix
variable {ι : Type*} {r d : ℕ}

/-- The effective key is the original row multiplied by the remaining factors. -/
theorem carried_key (x : Direction d)
    (k : ι → Direction d) (b : ι → ℝ) (l : List ι) (hb : ∀ t ∈ l, b t ∈ Set.Icc (0:ℝ) 1) :
    let P := (l.map fun t => 1 - b t • vecMulVec (k t).val (k t).val).prod
    dotProduct (x.val ᵥ* P) (x.val ᵥ* P) ≤ 1 := by
  have h := prefix_energy (replicateRow (Fin 1) x.val) k b l hb
  dsimp only at h
  have hu := row_energy x.val 1
  simp only [Matrix.mul_one, vecMul_one, unit_dot] at hu
  rw [row_energy,hu] at h
  exact h

/-- The deterministic decomposition for the fresh noise in Section 3.7. -/
theorem erase_dynamics (M : Matrix (Fin r) (Fin d) ℝ) (k : ι → Direction d)
    (v : ι → Direction r) (b : ι → ℝ) (l : List ι) :
    let X := fun t => 1 - b t • vecMulVec (k t).val (k t).val
    l.foldl (fun S t => S * X t + (4:ℝ) • vecMulVec (v t).val (k t).val) M =
      M * (l.map X).prod + (4:ℝ) • ∑ i : Fin l.length, vecMulVec (v l[i.val]).val
        ((k l[i.val]).val ᵥ* ((l.drop (i.val+1)).map X).prod) := by
  intro X
  rw [affine_products M X (fun t => (4:ℝ) • vecMulVec (v t).val (k t).val), Finset.smul_sum]
  simp only [Matrix.smul_mul, vecMulVec_mul]

end CausalEraseGatesRaiseLinearAttentionRecall
