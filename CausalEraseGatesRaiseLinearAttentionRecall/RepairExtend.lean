/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.RepairFresh

/-!
# Correction tests on old and new indices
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

/-- Extend the old score test to the incoming indices. This is shared
by the first write and the symmetric erase repair. -/
theorem repair_extend (hu : 1 ≤ u)
    (hj : Disjoint P J)
    {G : Matrix (Fin r) (Fin d) ℝ} {ρ : Fin m → Fin m → ℝ}
    (hzero : ∀ i j, i ∈ J ∨ j ∈ J → ρ i j = 0)
    (hrow : ∀ j ∈ P, ‖B G x j‖ ≤ exp (log d/2-100000*u))
    (hcol : ∀ i ∈ P, ‖A G x i‖ ≤ exp (log r/2-100000*u))
    (hscore : ∀ i ∈ P, ∀ j ∈ P, |Y G x i j-ρ i j| ≤ exp (-100000*u))
    (hfr : (∀ i ∈ J, ‖A G x i‖ ≤ exp (log r/2-15000*u)) ∧
      ∀ i j, (i ∈ J → (j ∈ J ∨ ‖B G x j‖^2 ≤ exp (log d-100000*u)) →
        |Y G x i j| ≤ exp (-15000*u)) ∧
        (i ∉ J → j ∈ J → ‖A G x i‖^2 ≤ exp (log r-100000*u) →
        |Y G x i j| ≤ exp (-15000*u))) :
    (∀ i ∈ P ∪ J, ‖A G x i‖ ≤ exp (log r/2-15000*u)) ∧
    ∀ i ∈ P ∪ J, ∀ j ∈ P ∪ J, |Y G x i j-ρ i j| ≤ exp (-15000*u) := by
  have aux {z t : ℝ} (hz : 0 ≤ z) (ht : z ≤ exp (t/2-100000*u)) :
      z^2 ≤ exp (t-100000*u) := by
    refine (pow_le_pow_left₀ hz ht 2).trans ?_
    rw [← exp_nat_mul,exp_le_exp]
    norm_num
    linarith
  constructor
  · intro i hi
    rcases Finset.mem_union.mp hi with hi|hi
    · exact (hcol i hi).trans (exp_le_exp.mpr (by linarith))
    exact hfr.1 i hi
  intro i hi j hj'
  rcases Finset.mem_union.mp hi with hi|hi
  · rcases Finset.mem_union.mp hj' with hj'|hj'
    · exact (hscore i hi j hj').trans (exp_le_exp.mpr (by linarith))
    rw [hzero i j (.inr hj'),sub_zero]
    exact (hfr.2 i j).2 (Finset.disjoint_left.mp hj hi) hj' (aux (norm_nonneg _) (hcol i hi))
  rw [hzero i j (.inl hi),sub_zero]
  exact (hfr.2 i j).1 hi ((Finset.mem_union.mp hj').elim
    (fun h => Or.inr (aux (norm_nonneg _) (hrow j h))) Or.inl)

end CausalEraseGatesRaiseLinearAttentionRecall
