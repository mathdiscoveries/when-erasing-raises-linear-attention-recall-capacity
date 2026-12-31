/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.MainOperator

/-!
# Key covariance and squared projections
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {d m : ℕ}

/-- Turn the operator estimate on the keys into the uniform projection
estimate used by the list lemma. -/
theorem keys_quadratic (k : Fin m → Direction d) (I : Finset (Fin m))
    (z : Direction d) :
    (∑ j ∈ I, ⟪z.val,(k j).val⟫_ℝ ^ 2) ≤ ‖∑ j ∈ I, vecMulVec (k j).val (k j).val‖ := by
  let M := ∑ j ∈ I, vecMulVec (k j).val (k j).val
  have he (j : Fin m) : (vecMulVec (k j).val (k j).val).toEuclideanLin z.val =
      ⟪z.val,(k j).val⟫_ℝ • (k j).val := by
    ext i
    simp [vecMulVec_mulVec,EuclideanSpace.inner_eq_star_dotProduct,mul_comm]
  calc
    _ = ⟪z.val,M.toEuclideanLin z.val⟫_ℝ := by
      simp only [M,map_sum,LinearMap.sum_apply,he,inner_sum,real_inner_smul_right,sq]
    _ ≤ ‖z.val‖ * ‖M.toEuclideanLin z.val‖ := real_inner_le_norm _ _
    _ ≤ ‖M‖ := by
      rw [mem_sphere_zero_iff_norm.mp z.property,one_mul]
      have h := l2_opNorm_mulVec M z.val
      rwa [mem_sphere_zero_iff_norm.mp z.property,mul_one] at h

theorem keys_covariance_measurable {α : Type} [MeasurableSpace α]
    {k : α → Fin m → Direction d} (hk : ∀ j, Measurable fun z => k z j)
    (I : Finset (Fin m)) :
    Measurable fun z => ∑ j ∈ I, vecMulVec (k z j).val (k z j).val := by
  have hc : Continuous fun x : Direction d => vecMulVec x.val x.val := by
    apply continuous_matrix
    intro i j
    simp only [vecMulVec_apply]
    fun_prop
  exact Finset.measurable_fun_sum _ (fun j _ => hc.measurable.comp (hk j))
end CausalEraseGatesRaiseLinearAttentionRecall
