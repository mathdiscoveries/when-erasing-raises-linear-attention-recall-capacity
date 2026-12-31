/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.BlockLimit

/-!
# The neighbour estimate at the residual energy cutoff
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

open scoped Matrix.Norms.Frobenius
variable {r q p : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin r)

theorem sparse_residual (hq : 0 < q) (hn : n = min r d) (hn' : 0 < n)
    (hd : 0 < d) (y : Fin m → Direction d)
    {ϑ c ρ η a κ F : ℝ} (hc : 0 < c) (hρ : 0 < ρ)
    (hη : 0 < η) (ha : 0 < a) (hκ : 0 < κ) (hf : 0 < F)
    (hc' : c^2 ≤ ρ^2*η*a*κ/4) (hp : κ*n/2 ≤ p)
    (s : Finset (Fin m)) (hs : ϑ*m ≤ s.card)
    (u : Fin m → W) (hu : ∀ i ∈ s, ‖u i‖ ≤ 1)
    (R : Matrix (Fin r) (Fin d) ℝ) (hg : a*F^2 ≤ ‖R‖^2)
    (hr : ∀ v, ‖R.toEuclideanLin.adjoint v‖^2 ≤ F^2/p*‖v‖^2)
    (ho : ∀ i ∈ s, ∃ z : ℝ, R.toEuclideanLin (y i).val = z • u i ∧
      0 ≤ z ∧ η/2*‖R‖^2 ≤ (d:ℝ)*z^2)
    (h : ∀ (f : Fin m → Fin (m/q+1)) (Y : A), ‖Y‖ ≤ 1 →
      ∀ v : Fin (m/q+1) → V, ‖v‖ ≤ 1 →
      ∑ j, ⟪Y (v (f j)),(y j).val⟫_ℝ ≤ 4*(m*(ϑ*c/16*√((n:ℝ)/d)))) :
    ∃ g ⊆ s, s.card ≤ 2*g.card ∧ ∀ i ∈ g,
      (s.filter fun j => ρ < ⟪u i,u j⟫_ℝ).card ≤ 4*q := by
  have hp' : (0:ℝ) < p := lt_of_lt_of_le (by positivity) hp
  refine sparse_poles hq hn y s u hu R (by positivity : 0 < √(F^2/p))
    (by positivity : 0 < c*√((n:ℝ)/d)) hρ ?_ ?_ ?_
  · simp only [Real.sq_sqrt (by positivity : 0 ≤ F^2/p)]
    exact hr
  · intro i hi
    obtain ⟨z,hz,hz',he⟩ := ho i hi
    refine ⟨z,hz,(sq_le_sq₀ (by positivity) (by positivity)).mp ?_⟩
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    have hl := (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ η/2)).trans he
    calc
      _ ≤ F^2/p * (ρ^2*η*a*κ/4 * ((n:ℝ)/d)) := by gcongr
      _ = ρ^2*((κ*n/2)/p)*(η/2*(a*F^2)/d) := by ring
      _ ≤ ρ^2*1*z^2 := by
        gcongr
        · exact div_le_one_of_le₀ hp hp'.le
        · exact (div_le_iff₀' (by positivity)).mpr hl
      _ = _ := by ring
  · intro f Y hY v hv
    refine (h f Y hY v hv).trans ?_
    linarith [mul_le_mul_of_nonneg_right hs (show 0 ≤ c*√((n:ℝ)/d) by positivity)]

end CausalEraseGatesRaiseLinearAttentionRecall
