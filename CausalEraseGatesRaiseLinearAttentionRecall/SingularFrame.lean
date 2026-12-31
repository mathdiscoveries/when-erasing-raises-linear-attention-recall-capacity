/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.MatrixEnergy
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Left singular directions and Frobenius mass in the converse
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix
open scoped InnerProductSpace RealInnerProductSpace Matrix.Norms.Frobenius
variable {r d q : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin r)
local notation "K" => EuclideanSpace ℝ (Fin d)

theorem adjoint_mass (S : Matrix (Fin r) (Fin d) ℝ) (e : OrthonormalBasis (Fin r) ℝ V) :
    ∑ i, ‖S.toEuclideanLin.adjoint (e i)‖^2 = ‖S‖^2 := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  simp_rw [← b.sum_sq_inner_left,LinearMap.adjoint_inner_left]
  rw [Finset.sum_comm]
  simp_rw [e.sum_sq_inner_right]
  rw [frobenius_norm_def,← Real.sqrt_eq_rpow,Real.sq_sqrt (by positivity),Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ‖(WithLp.toLp 2 (S *ᵥ (b j).ofLp) : V)‖^2 = _
  simp [PiLp.norm_sq_eq_of_L2,b,EuclideanSpace.single]

theorem singular_frame (T : V →ₗ[ℝ] K) :
    ∃ e : OrthonormalBasis (Fin r) ℝ V, Antitone (fun i => ‖T (e i)‖^2) ∧
      ∀ v, ‖T v‖^2 = ∑ i, ‖T (e i)‖^2 * ⟪e i,v⟫_ℝ^2 := by
  have hs := T.isSymmetric_adjoint_comp_self
  have hr : Module.finrank ℝ V = r := by simp
  let e := hs.eigenvectorBasis hr
  have hw (i) : ‖T (e i)‖^2 = hs.eigenvalues hr i := by
    rw [← real_inner_self_eq_norm_sq,← LinearMap.adjoint_inner_left,
      ← LinearMap.comp_apply,show (T.adjoint ∘ₗ T) (e i) =
        hs.eigenvalues hr i • e i from hs.apply_eigenvectorBasis hr i,
      real_inner_smul_left,real_inner_self_eq_norm_sq,e.orthonormal.1 i,one_pow,mul_one]
  refine ⟨e,fun i j hij => ?_,fun v => ?_⟩
  · simp only [hw]
    exact hs.eigenvalues_antitone hr hij
  rw [← real_inner_self_eq_norm_sq,← LinearMap.adjoint_inner_right,
    ← LinearMap.comp_apply,← e.sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm (e i) v,← e.repr_apply_apply ((T.adjoint ∘ₗ T) v),
    show e.repr ((T.adjoint ∘ₗ T) v) i = hs.eigenvalues hr i * e.repr v i
      from hs.eigenvectorBasis_apply_self_apply hr v i, e.repr_apply_apply,hw]
  ring

theorem frame_mass (hqr : q ≤ r) {w : Fin r → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∑ i : Fin q, w (Fin.castLE hqr i) ≤ ∑ j, w j := by
  have hin : Function.Injective (Fin.castLE hqr) := fun _ _ h =>
    Fin.ext (congrArg (fun j : Fin r => j.val) h)
  rw [← Finset.sum_image (f := w) (s := Finset.univ) (Set.injOn_of_injective hin)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hw j)

theorem frame_tail (hq : 0 < q) (hqr : q ≤ r) {w : Fin r → ℝ}
    (hw : ∀ i, 0 ≤ w i) (ha : Antitone w) {j : Fin r} (hj : q ≤ j.val) :
    w j ≤ (∑ i, w i)/q := by
  rw [le_div_iff₀ (by positivity),mul_comm]
  refine le_trans (b := ∑ _i : Fin q, w j) (by simp) ?_
  exact (Finset.sum_le_sum fun i _ => ha (show Fin.castLE hqr i ≤ j from
    Nat.le_trans (Nat.le_of_lt i.isLt) hj)).trans (frame_mass hqr hw)

end CausalEraseGatesRaiseLinearAttentionRecall
