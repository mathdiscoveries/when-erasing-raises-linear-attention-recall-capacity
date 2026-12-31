/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Covariance
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Diagonalization of the weighted key covariance
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open scoped InnerProductSpace RealInnerProductSpace
variable {d m : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem key_basis (y : Fin m → Direction d) (a : Fin m → ℝ) :
    ∃ (e : OrthonormalBasis (Fin d) ℝ V) (w : Fin d → ℝ),
      (∀ k, w k = ∑ i, (a i*⟪e k,(y i).val⟫_ℝ)^2) ∧
      (∑ k, w k) = ∑ i, (a i)^2 ∧
      ∀ c : Fin d → ℝ,
        ∑ i, (∑ k, c k*(a i*⟪e k,(y i).val⟫_ℝ))^2 = ∑ k, w k*(c k)^2 := by
  let H : V →ₗ[ℝ] V :=
    { toFun := fun x => ∑ i, ((a i)^2*⟪x,(y i).val⟫_ℝ) • (y i).val
      map_add' := by intro x z; simp_rw [inner_add_left,mul_add,add_smul,Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        simp only [real_inner_smul_left,RingHom.id_apply,Finset.smul_sum,smul_smul]
        exact Finset.sum_congr rfl fun _ _ => by rw [mul_left_comm] }
  have hf (x z : V) :
      ⟪H x,z⟫_ℝ = ∑ i, (a i*⟪x,(y i).val⟫_ℝ)*(a i*⟪z,(y i).val⟫_ℝ) := by
    simp only [H,LinearMap.coe_mk,AddHom.coe_mk,sum_inner,real_inner_smul_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm (y i).val z]
    ring
  have hs : H.IsSymmetric := by
    intro x z
    rw [real_inner_comm (H z) x,hf,hf]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hd : Module.finrank ℝ V = d := by simp
  let e := hs.eigenvectorBasis hd
  let w := hs.eigenvalues hd
  have he (k) : H (e k) = w k • e k := hs.apply_eigenvectorBasis hd k
  have hw (k) : w k = ∑ i, (a i*⟪e k,(y i).val⟫_ℝ)^2 := by
    have h := hf (e k) (e k)
    rw [he,real_inner_smul_left,real_inner_self_eq_norm_sq,e.orthonormal.1 k,
      one_pow,mul_one] at h
    simpa only [sq] using h
  refine ⟨e,w,hw,?_,fun c => ?_⟩
  · simp_rw [hw,mul_pow]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,e.sum_sq_inner_right,
      fun i => mem_sphere_zero_iff_norm.mp (y i).property,one_pow,mul_one]
  let x := ∑ k, c k • e k
  have hx (k) : ⟪e k,x⟫_ℝ = c k := by
    change ⟪e k,∑ j, (WithLp.toLp 2 c : V) j • e j⟫_ℝ = c k
    rw [e.sum_repr_symm,← e.repr_apply_apply,LinearIsometryEquiv.apply_symm_apply]
  calc
    _ = ⟪H x,x⟫_ℝ := by
      rw [hf]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← sq]
      unfold x
      simp_rw [sum_inner,real_inner_smul_left,Finset.mul_sum,mul_left_comm (a i)]
    _ = _ := by
      change ⟪H (∑ k, c k • e k),x⟫_ℝ = _
      simp_rw [map_sum,map_smul,he,sum_inner,real_inner_smul_left,hx]
      exact Finset.sum_congr rfl fun _ _ => by ring

end CausalEraseGatesRaiseLinearAttentionRecall
