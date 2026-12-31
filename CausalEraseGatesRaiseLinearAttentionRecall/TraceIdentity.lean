/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Identity

/-!
# Pointwise sum of the rotation derivatives for a fixed row
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
variable {q : ℕ}
local notation "W" => Fin q → ℝ

/-- Sum the derivatives for a fixed row. -/
theorem row_derivatives (B : Matrix (Fin q) (Fin q) ℝ) (i : Fin q)
    (x : W) (hx : x ⬝ᵥ x = 1) :
    (∑ j, let v := (2*x i) • Pi.single j (1:ℝ) - (2*x j) • Pi.single i (1:ℝ)
          (B *ᵥ v) i * x j + (B *ᵥ x) i * v j +
            (B *ᵥ x) i * x j * ((q:ℝ)/2 * (v ⬝ᵥ (B *ᵥ x)))) =
      2*((q:ℝ)*(x i*(B *ᵥ x) i) - B i i) +
        q*((x ⬝ᵥ (B *ᵥ x))*(x i*(B *ᵥ x) i) - (B *ᵥ x) i * (B *ᵥ x) i) := by
  let y := B *ᵥ x
  let f (j : Fin q) :=
    2*x i*(B i j*x j) - 2*B i i*(x j*x j) + 2*y i*x i -
      (if j = i then 2*y i*x i else 0) + q*(x i*y i)*(x j*y j) - q*y i*y i*(x j*x j)
  have he (j : Fin q) :
      let v := (2*x i) • Pi.single j (1:ℝ) - (2*x j) • Pi.single i (1:ℝ)
      (B *ᵥ v) i * x j + y i * v j + y i * x j * ((q:ℝ)/2 * (v ⬝ᵥ y)) = f j := by
    dsimp only
    rw [mulVec_sub, mulVec_smul, mulVec_smul, mulVec_single_one, mulVec_single_one,
      sub_dotProduct, smul_dotProduct, smul_dotProduct, single_dotProduct, single_dotProduct]
    by_cases h : j = i
    · subst j
      simp [f]
      ring
    simp [f,h]
    ring
  refine (Finset.sum_congr rfl fun j _ => he j).trans ?_
  have hy : (∑ j, B i j*x j) = y i := rfl
  change ∑ j, x j*x j = 1 at hx
  simp only [f, Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,hx,hy]
  change _ = 2*((q:ℝ)*(x i*y i) - B i i) + q*((∑ j, x j*y j)*(x i*y i) - y i*y i)
  ring

end CausalEraseGatesRaiseLinearAttentionRecall
