/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Residual
public import CausalEraseGatesRaiseLinearAttentionRecall.Restricted
public import CausalEraseGatesRaiseLinearAttentionRecall.AverageScore

/-!
# The split into a low rank matrix and a residual with bounded operator norm
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix
open scoped InnerProductSpace RealInnerProductSpace Matrix.Norms.Frobenius
variable {r d q : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin r)
local notation "K" => EuclideanSpace ℝ (Fin d)
local notation "E" => EuclideanSpace ℝ (Fin q)

theorem spectral_split (S : Matrix (Fin r) (Fin d) ℝ) (hq : 0 < q) (hqr : q ≤ r) :
    ∃ (R : Matrix (Fin r) (Fin d) ℝ) (X : E →L[ℝ] V) (W : PiLp 2 (fun _ : Fin q => K)),
      ‖X‖ ≤ 1 ∧ ‖W‖ ≤ ‖S‖ ∧
      (∀ v, ‖R.toEuclideanLin.adjoint v‖^2 ≤ ‖S‖^2/q * ‖v‖^2) ∧
      (∀ k k', ⟪S.toEuclideanLin k - R.toEuclideanLin k,R.toEuclideanLin k'⟫_ℝ = 0) ∧
      ∀ (v : V) (k : K), v.ofLp ⬝ᵥ (S *ᵥ k.ofLp) = v.ofLp ⬝ᵥ (R *ᵥ k.ofLp) +
        ∑ b, ⟪X (EuclideanSpace.basisFun (Fin q) ℝ b),v⟫_ℝ * ⟪W b,k⟫_ℝ := by
  obtain ⟨f,P,hf,hP,hm,hb⟩ := residual_frame S hq hqr
  obtain ⟨X,hX,hfX⟩ := frame_map hf
  let T := S.toEuclideanLin.adjoint
  let R := Matrix.toEuclideanLin.symm (T.comp P).adjoint
  let W : PiLp 2 (fun _ : Fin q => K) := WithLp.toLp 2 fun i => T (f i)
  have hr : R.toEuclideanLin.adjoint = T.comp P := by
    rw [show R.toEuclideanLin = (T.comp P).adjoint from
      LinearEquiv.apply_symm_apply Matrix.toEuclideanLin _, LinearMap.adjoint_adjoint]
  have hscore (v : V) (k : K) :
      ⟪S.toEuclideanLin.adjoint v,k⟫_ℝ = ⟪R.toEuclideanLin.adjoint v,k⟫_ℝ +
        ∑ i, ⟪f i,v⟫_ℝ * ⟪W i,k⟫_ℝ := by
    rw [hr,LinearMap.comp_apply,hP,map_sub,map_sum,inner_sub_left]
    simp only [map_smul,sum_inner,real_inner_smul_left,W,sub_add_cancel,T]
  refine ⟨R,X,W,hX,?_,?_,?_,?_⟩
  · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),PiLp.norm_sq_eq_of_L2]
    exact hm
  · rw [hr]
    exact hb
  · intro k k'
    have hz (i) : ⟪f i,R.toEuclideanLin k'⟫_ℝ = 0 := by
      have hi : P (f i) = 0 := by
        rw [hP]
        simp [orthonormal_iff_ite.mp hf,ite_smul]
      rw [← LinearMap.adjoint_inner_left,hr,LinearMap.comp_apply,hi,map_zero,inner_zero_left]
    have hh := hscore (R.toEuclideanLin k') k
    simp only [hz,zero_mul,Finset.sum_const_zero,add_zero,LinearMap.adjoint_inner_left] at hh
    rw [real_inner_comm,inner_sub_right,hh,sub_self]
  intro v k
  simp only [adjoint_score,hfX,hscore]

end CausalEraseGatesRaiseLinearAttentionRecall
