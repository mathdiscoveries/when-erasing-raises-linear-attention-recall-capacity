/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.KeyBasis
public import CausalEraseGatesRaiseLinearAttentionRecall.LinearVector

/-!
# Individual variance bounds and squared projected lengths in an orthonormal key basis
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
variable {r d m l : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin r)
local notation "K" => EuclideanSpace ℝ (Fin d)

theorem key_bound (hd : 0 < d) (hm : 0 < m)
    {y : Fin m → Direction d} (hy : ∀ x : Direction d,
      projectionEnergy y Finset.univ x.val ≤ 2*(m:ℝ))
    {T : ℝ} {a : Fin m → ℝ} (ha : ∀ i, |a i| ≤ 2*T/√m)
    (e : OrthonormalBasis (Fin d) ℝ K) (k : Fin d) :
    ∑ i, (a i*⟪e k,(y i).val⟫_ℝ)^2 ≤ 8*T^2/d := by
  have h := hy ⟨e k,mem_sphere_zero_iff_norm.mpr (e.orthonormal.1 k)⟩
  unfold projectionEnergy at h
  calc
    _ ≤ ∑ i, ((2*T/√m)^2/d)*(d*⟪e k,(y i).val⟫_ℝ^2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_pow,← mul_assoc,div_mul_cancel₀ _ (by positivity : (d:ℝ) ≠ 0)]
      exact mul_le_mul_of_nonneg_right (by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (ha i) 2) (sq_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2*T/√m)^2/d)).trans_eq ?_
      rw [div_pow,Real.sq_sqrt (by positivity)]
      field_simp
      ring

theorem projected_length (y : Fin m → Direction d) (a : Fin m → ℝ)
    (X : Fin l → V) (x : Fin m → Direction r) (e : OrthonormalBasis (Fin d) ℝ K) :
    ∑ j : Fin l × Fin d, (∑ i, (a i*⟪e j.2,(y i).val⟫_ℝ)*⟪X j.1,(x i).val⟫_ℝ)^2 =
    ∑ b, ‖∑ i, (a i*⟪X b,(x i).val⟫_ℝ) • (y i).val‖^2 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← e.sum_sq_inner_right]
  simp_rw [inner_sum,real_inner_smul_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

end CausalEraseGatesRaiseLinearAttentionRecall
