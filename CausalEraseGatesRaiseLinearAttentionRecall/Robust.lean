/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.NetTransfer

/-!
# Simultaneous deterministic covariance bounds from good net events
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


variable {q m : ℕ} {θ : ℝ} {N : Finset (Direction q)}

theorem robust_bounds (y : Fin m → Direction q)
    (hθ : 0 < θ) (ht : θ ≤ 1/16)
    (hc : ∀ x : Direction q, ∃ u ∈ N, dist x.val u.val ≤ θ)
    (hu : ∀ u ∈ N, projectionEnergy y Finset.univ u.val ≤ 3/2*(m:ℝ))
    (hl : ∀ u ∈ N, ∀ s : Finset (Fin m), (1-4*θ^2)*m ≤ s.card →
      (1-8*θ)*m ≤ projectionEnergy y s u.val) (x : Direction q) :
    projectionEnergy y Finset.univ x.val ≤ 2*(m:ℝ) ∧
      ∀ s : Finset (Fin m), (1-4*θ^2)*m ≤ s.card →
        (1-16*θ)*m ≤ projectionEnergy y s x.val := by
  obtain ⟨v,hv⟩ := energy_max y x
  let H := projectionEnergy y Finset.univ v.val
  have hp : 0 ≤ H := by
    unfold H projectionEnergy
    exact Finset.sum_nonneg fun _ _ => by positivity
  have hsmall (z : EuclideanSpace ℝ (Fin q)) (hz : ‖z‖ ≤ θ) :
      projectionEnergy y Finset.univ z ≤ θ^2*H :=
    (hv z).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz 2) hp)
  have hh : H ≤ 2*(m:ℝ) := by
    obtain ⟨u,hu',hd⟩ := hc v
    rw [dist_eq_norm] at hd
    have hb := energy_transfer y Finset.univ v.val u.val (show (0:ℝ) < 1/4 by norm_num)
    have hs := (hsmall _ hd).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hθ.le ht 2) hp)
    change H ≤ _ at hb
    linarith [hu u hu',Nat.cast_nonneg (α := ℝ) m]
  constructor
  · have h := hv x.val
    rw [mem_sphere_zero_iff_norm.mp x.property,one_pow,one_mul] at h
    exact h.trans hh
  intro s hs
  obtain ⟨u,hu',hd⟩ := hc x
  rw [dist_comm,dist_eq_norm] at hd
  have hb := (hl u hu' s hs).trans (energy_transfer y s u.val x.val hθ)
  have hs' := (hsmall _ hd).trans (mul_le_mul_of_nonneg_left hh (sq_nonneg _))
  have haux : (1+1/θ)*projectionEnergy y Finset.univ (u.val-x.val) ≤ 4*θ*m := by
    calc
      _ ≤ (1+1/θ)*(θ^2*(2*m)) := mul_le_mul_of_nonneg_left hs' (by positivity)
      _ = (1+θ)*(2*θ*m) := by field_simp; ring
      _ ≤ 2*(2*θ*m) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ (show 0 < 1+θ by positivity)
  linarith [show 0 ≤ θ*m by positivity,show 0 ≤ θ^2*m by positivity]

end CausalEraseGatesRaiseLinearAttentionRecall
