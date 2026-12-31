/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.CoverTest
public import CausalEraseGatesRaiseLinearAttentionRecall.Pick

/-!
# A common neighbour bound in both orders of the dimensions
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
variable {n d m l : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "K" => EuclideanSpace ℝ (Fin d)
local notation "A" => (V →L[ℝ] K)
local notation "B" => (Fin l → V)

variable {r q : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin r)

theorem factor_poles (P : W →L[ℝ] K) (hp : ‖P‖ ≤ 1)
    (s : Finset (Fin m)) (u : Fin m → W) (hu : ∀ i ∈ s, ‖u i‖ ≤ 1)
    (he : n = min r d) :
    ∃ (X : A) (v : Fin m → V), ‖X‖ ≤ 1 ∧ (∀ i ∈ s, ‖v i‖ ≤ 1) ∧
      ∀ i, X (v i) = P (u i) := by
  rcases le_total r d with h|h
  · rw [min_eq_left h] at he
    subst n
    exact ⟨P,u,hp,hu,fun _ => rfl⟩
  · rw [min_eq_right h] at he
    subst n
    refine ⟨ContinuousLinearMap.id ℝ K,fun i => P (u i),
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by simp),?_,fun _ => rfl⟩
    intro i hi
    exact (P.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans
      (by rw [one_mul]; exact hu i hi))

theorem sparse_poles (hq : 0 < q) (hn : n = min r d) (y : Fin m → Direction d)
    (s : Finset (Fin m)) (u : Fin m → W) (hu : ∀ i ∈ s, ‖u i‖ ≤ 1)
    (R : Matrix (Fin r) (Fin d) ℝ) {F c ρ : ℝ} (hf : 0 < F) (hc : 0 < c)
    (hρ : 0 < ρ)
    (hr : ∀ v, ‖R.toEuclideanLin.adjoint v‖^2 ≤ F^2*‖v‖^2)
    (ho : ∀ i ∈ s, ∃ z : ℝ, R.toEuclideanLin (y i).val = z • u i ∧ F*c ≤ ρ*z)
    (h : ∀ (f : Fin m → Fin (m/q+1)) (Y : A), ‖Y‖ ≤ 1 →
      ∀ v : Fin (m/q+1) → V, ‖v‖ ≤ 1 →
      ∑ j, ⟪Y (v (f j)),(y j).val⟫_ℝ ≤ s.card*c/4) :
    ∃ g ⊆ s, s.card ≤ 2*g.card ∧ ∀ i ∈ g,
      (s.filter fun j => ρ < ⟪u i,u j⟫_ℝ).card ≤ 4*q := by
  let P := F⁻¹ • R.toEuclideanLin.adjoint.toContinuousLinearMap
  have hp : ‖P‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
    intro v
    change ‖F⁻¹ • R.toEuclideanLin.adjoint v‖ ≤ 1*‖v‖
    rw [norm_smul,Real.norm_of_nonneg (by positivity),one_mul,inv_mul_le_iff₀ hf]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by rw [mul_pow]; exact hr v)
  obtain ⟨X,v,hX,hv,he⟩ := factor_poles P hp s u hu hn
  refine cover_limit hq s (fun i j => ρ < ⟪u i,u j⟫_ℝ)
    (fun i j => by rw [real_inner_comm]) X hX v hv hc ?_ h
  intro i _ j hj hij
  obtain ⟨z,hz,hz'⟩ := ho j hj
  have hzp : 0 < z := pos_of_mul_pos_right ((mul_pos hf hc).trans_le hz') hρ.le
  rw [he]
  change c ≤ ⟪F⁻¹ • R.toEuclideanLin.adjoint (u i),(y j).val⟫_ℝ
  rw [real_inner_smul_left,le_inv_mul_iff₀ hf,LinearMap.adjoint_inner_left,hz,
    real_inner_smul_right,mul_comm z]
  exact hz'.trans (mul_le_mul_of_nonneg_right hij.le hzp.le)

end CausalEraseGatesRaiseLinearAttentionRecall
