/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.ProductContraction
public import CausalEraseGatesRaiseLinearAttentionRecall.KeyCovariance

/-!
# Uniform control of subproducts by the empirical key covariance
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {d m : ℕ}

/-- Compare the image of a fixed vector after a single erase to its
original position. Completing a square pays only for the original projection. -/
theorem erase_displacement (x y : EuclideanSpace ℝ (Fin d)) (k : Direction d)
    {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1) :
    ‖y - (b*⟪y,k.val⟫_ℝ) • k.val - x‖^2 ≤ ‖y-x‖^2 + b*⟪x,k.val⟫_ℝ^2 := by
  rw [sub_right_comm,norm_sub_sq_real,real_inner_smul_right,inner_sub_left,
    norm_smul,mem_sphere_zero_iff_norm.mp k.property,mul_one,Real.norm_eq_abs,sq_abs]
  have ha := mul_nonneg hb.1 (sq_nonneg (⟪x,k.val⟫_ℝ - ⟪y,k.val⟫_ℝ))
  have hc := mul_nonneg (mul_nonneg hb.1 (sub_nonneg.mpr hb.2)) (sq_nonneg ⟪y,k.val⟫_ℝ)
  linarith

theorem product_displacement (x : Direction d) (k : Fin m → Direction d)
    (b : Fin m → ℝ) (l : List (Fin m)) (hl : l.Nodup)
    (hb : ∀ t ∈ l, b t ∈ Set.Icc (0:ℝ) 1) :
    let P := (l.map fun t => 1 - b t • vecMulVec (k t).val (k t).val).prod
    ‖P.toEuclideanLin x.val - x.val‖^2 ≤ ∑ t ∈ l.toFinset, b t*⟪x.val,(k t).val⟫_ℝ^2 := by
  induction l with
  | nil => simp
  | cons t l ih =>
    let P := (l.map fun i => 1 - b i • vecMulVec (k i).val (k i).val).prod
    let y := P.toEuclideanLin x.val
    have hY : ((1 - b t • vecMulVec (k t).val (k t).val) * P).toEuclideanLin x.val =
        y - (b t*⟪y,(k t).val⟫_ℝ) • (k t).val := by
      ext j
      simp [y,-Matrix.mulVec_mulVec,vecMulVec_mulVec,
        EuclideanSpace.inner_eq_star_dotProduct,mul_comm,mul_left_comm]
    obtain ⟨ht,hn⟩ := List.nodup_cons.mp hl
    simp only [List.map_cons,List.prod_cons,List.toFinset_cons]
    rw [hY,Finset.sum_insert (by simpa using ht),add_comm]
    exact (erase_displacement x.val y (k t) (hb t (by simp))).trans
      (add_le_add (ih hn (fun i hi => hb i (List.mem_cons_of_mem _ hi))) le_rfl)

/-- A single covariance test controls the distance to the identity for
all subproducts, even when the rates depend on the keys. -/
theorem subproduct_norm [NeZero d] (k : Fin m → Direction d)
    (b : Fin m → ℝ) (J : Finset (Fin m)) {B H : ℝ} (hB : 0 ≤ B)
    (hb : ∀ t ∈ J, b t ∈ Set.Icc (0:ℝ) 1) (hu : ∀ t ∈ J, b t ≤ B)
    (hc : ‖∑ t ∈ J, vecMulVec (k t).val (k t).val‖ ≤ H)
    (l : List (Fin m)) (hl : l.Nodup) (hs : l.toFinset ⊆ J) :
    ‖(l.map fun t => 1 - b t • vecMulVec (k t).val (k t).val).prod - 1‖ ≤ √(B*H) := by
  let P := (l.map fun t => 1 - b t • vecMulVec (k t).val (k t).val).prod
  have h (x : Direction d) : ‖(P - 1).toEuclideanLin x.val‖ ≤ √(B*H) := by
    simp only [map_sub,LinearMap.sub_apply]
    have hi : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x.val = x.val := by simp
    rw [hi]
    refine Real.le_sqrt_of_sq_le ((product_displacement x k b l hl
      (fun i hi => hb i (hs (List.mem_toFinset.mpr hi)))).trans ?_)
    calc
      _ ≤ ∑ t ∈ l.toFinset, B*⟪x.val,(k t).val⟫_ℝ^2 :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hu i (hs hi)) (sq_nonneg _)
      _ ≤ B*H := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg hs
          (fun i _ _ => sq_nonneg _)).trans ((keys_quadratic k J x).trans hc)) hB
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun y => ?_
  change ‖(P - 1).toEuclideanLin y‖ ≤ √(B*H)*‖y‖
  obtain ⟨x,hx⟩ := unit_factor y
  rw [← hx,map_smul,norm_smul,norm_smul,mem_sphere_zero_iff_norm.mp x.property,mul_one,
    mul_comm (√_)]
  exact mul_le_mul_of_nonneg_left (h x) (norm_nonneg _)
end CausalEraseGatesRaiseLinearAttentionRecall
