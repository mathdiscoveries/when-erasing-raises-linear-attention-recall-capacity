/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.LargeScores

/-!
# Restricted energy bound after splitting off a low rank part
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace RealInnerProductSpace
variable {m r d l : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin r)
local notation "K" => EuclideanSpace ℝ (Fin d)

theorem restricted_scores {T a F η κ : ℝ} {y : Fin m → Direction d} {x : Fin m → Direction r}
    (ht : 0 ≤ T) (ha : 0 < a) (hf : 0 < F) (hη : 0 ≤ η)
    (h : (y,x) ∉ flatFailure r d m (T/√a) η κ)
    (hl : (l:ℝ) ≤ κ*(min r d:ℕ)) (R : Matrix (Fin r) (Fin d) ℝ)
    {X : EuclideanSpace ℝ (Fin l) →L[ℝ] V} (hX : ‖X‖ ≤ 1)
    {W : PiLp 2 (fun _ : Fin l => K)} (hw : ‖W‖ ≤ F) {β : Fin m → ℝ}
    (hβ : ∀ i, β i = (x i).val ⬝ᵥ (R *ᵥ (y i).val) +
      ∑ b, ⟪X (EuclideanSpace.basisFun (Fin l) ℝ b),(x i).val⟫_ℝ *
        ⟪W b,(y i).val⟫_ℝ)
    (s : Finset (Fin m)) (hs : ∀ i ∈ s, |β i| ≤ T*F/√m) :
    √(∑ i ∈ s, (β i)^2) ≤ max (√a*F) (‖R‖ * √(1+η) + F*η) := by
  refine (diagonal_energy (by positivity) (residual_dual h hl R hX W hβ)
    s (by positivity : 0 < √a*F) ?_).trans
    (max_le_max le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_right hw hη)))
  intro i hi
  refine (hs i hi).trans_eq ?_
  rw [div_right_comm T (√a),← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  ring

end CausalEraseGatesRaiseLinearAttentionRecall
