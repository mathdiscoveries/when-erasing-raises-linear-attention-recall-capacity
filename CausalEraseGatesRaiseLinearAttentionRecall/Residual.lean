/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.SingularFrame
public import CausalEraseGatesRaiseLinearAttentionRecall.FrameMap

/-!
# Removing the leading left singular directions
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix
open scoped InnerProductSpace RealInnerProductSpace Matrix.Norms.Frobenius
variable {r d q : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin r)
local notation "K" => EuclideanSpace ℝ (Fin d)

theorem residual_frame (S : Matrix (Fin r) (Fin d) ℝ) (hq : 0 < q) (hqr : q ≤ r) :
    ∃ (f : Fin q → V) (P : V →ₗ[ℝ] V), Orthonormal ℝ f ∧
      (∀ v, P v = v - ∑ i, ⟪f i,v⟫_ℝ • f i) ∧
      (∑ i, ‖S.toEuclideanLin.adjoint (f i)‖^2) ≤ ‖S‖^2 ∧
      ∀ v, ‖S.toEuclideanLin.adjoint (P v)‖^2 ≤ ‖S‖^2/q * ‖v‖^2 := by
  let T := S.toEuclideanLin.adjoint
  obtain ⟨e,hw,he⟩ := singular_frame T
  let f := e ∘ Fin.castLE hqr
  have hf : Orthonormal ℝ f := e.orthonormal.comp _ (fun _ _ h =>
    Fin.ext (congrArg (fun j : Fin r => j.val) h))
  obtain ⟨P,hP,ho,hb⟩ := frame_complement hf
  let w (i : Fin r) := ‖T (e i)‖^2
  have hn (i) : 0 ≤ w i := sq_nonneg _
  have hm : ∑ i, w i = ‖S‖^2 := adjoint_mass S e
  refine ⟨f,P,hf,hP,(frame_mass hqr hn).trans_eq hm,fun v => ?_⟩
  refine (le_trans ?_ (mul_le_mul_of_nonneg_left (hb v) (by positivity : 0 ≤ ‖S‖^2/q)))
  change ‖T (P v)‖^2 ≤ _
  rw [he,← e.sum_sq_inner_right,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hj : q ≤ j.val
  · rw [← hm]
    exact mul_le_mul_of_nonneg_right (frame_tail hq hqr hn hw hj) (sq_nonneg _)
  have hh : ⟪e j,P v⟫_ℝ = 0 := ho v ⟨j.val,lt_of_not_ge hj⟩
  simp [hh]

theorem adjoint_score (S : Matrix (Fin r) (Fin d) ℝ) (v : V) (k : K) :
    v.ofLp ⬝ᵥ (S *ᵥ k.ofLp) = ⟪S.toEuclideanLin.adjoint v,k⟫_ℝ := by
  rw [LinearMap.adjoint_inner_left,EuclideanSpace.inner_eq_star_dotProduct]
  change _ = _ ⬝ᵥ star v.ofLp
  simp [dotProduct_comm]

end CausalEraseGatesRaiseLinearAttentionRecall
