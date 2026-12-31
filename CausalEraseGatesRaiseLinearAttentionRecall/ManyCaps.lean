/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.CapScore
public import CausalEraseGatesRaiseLinearAttentionRecall.WindowMiss
public import CausalEraseGatesRaiseLinearAttentionRecall.SparseResidual

/-!
# The large residual regime of Proposition 4.1 for a single late pair
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace Matrix.Norms.Frobenius
variable {m r d n q l : ℕ} [NeZero r] [NeZero d]
local notation "V" => EuclideanSpace ℝ (Fin r)
local notation "U" => EuclideanSpace ℝ (Fin n)
local notation "K" => EuclideanSpace ℝ (Fin d)
local notation "A" => Matrix (Fin r) (Fin d) ℝ
variable {ϑ η κ ρ a c P p z t : ℝ}

theorem many_caps (y : Fin m → Direction d) (S R : A)
    (hf : 0 < ‖S‖) (hη : 0 < η) (ha : 0 < a) (hϑ : 0 < ϑ)
    (hg : a*‖S‖^2 ≤ ‖R‖^2)
    (hr : ∀ v, ‖R.toEuclideanLin.adjoint v‖^2 ≤ ‖S‖^2/l * ‖v‖^2)
    (ho : ∀ k k', ⟪S.toEuclideanLin k - R.toEuclideanLin k,R.toEuclideanLin k'⟫_ℝ = 0)
    (s : Finset (Fin m)) (hs : 2*ϑ*m < s.card) (β : Fin m → ℝ)
    (ht : 0 < t)
    (he : ∀ i ∈ s, η/2*‖R‖^2 ≤ (d:ℝ)*‖R.toEuclideanLin (y i).val‖^2 ∧
      β i + z ≤ t*‖R.toEuclideanLin (y i).val‖)
    (hq : 0 < q) (hn : n = min r d) (hn' : 0 < n)
    (hc : 0 < c) (hρ : 0 < ρ) (hκ : 0 < κ)
    (hc' : c^2 ≤ ρ^2*η*a*κ/4) (hl : κ*n/2 ≤ l)
    (h : ∀ (f : Fin m → Fin (m/q+1)) (Y : U →L[ℝ] K), ‖Y‖ ≤ 1 →
      ∀ v : Fin (m/q+1) → U, ‖v‖ ≤ 1 →
      ∑ j, ⟪Y (v (f j)),(y j).val⟫_ℝ ≤ 4*(m*(ϑ*c/16*√((n:ℝ)/d))))
    (hp : 0 < p) (hp' : 2*P*((4*q:ℕ):ℝ) ≤ ϑ*m*p)
    (hb : 2*P*Real.exp (-((r:ℝ)*t^2/(1+ρ))) ≤ p^2)
    (hu : ∀ u : Direction r, 4*p ≤ (spherical r).real {x | t ≤ ⟪u.val,x.val⟫_ℝ}) :
    P ≤ ((spherical d).prod (spherical r)).real
      {w | ∃ i ∈ s, 0 ≤ ⟪(y i).val,w.1.val⟫_ℝ ∧
        β i + z ≤ w.2.val ⬝ᵥ (S *ᵥ (y i).val)} := by
  let _ := spherical_probability d
  let _ := spherical_probability r
  let B i := R.toEuclideanLin (y i).val
  let W i := S.toEuclideanLin (y i).val - B i
  choose u hu' using fun i => unit_factor (B i)
  have hs' : ϑ*m ≤ (s.card:ℝ) := by linarith [show 0 ≤ ϑ*m by positivity]
  obtain ⟨g,hg',hcard,hg''⟩ := sparse_residual hq hn hn' (NeZero.pos d) y hc hρ hη ha hκ
    hf hc' hl s hs' (fun i => (u i).val)
    (fun i _ => (mem_sphere_zero_iff_norm.mp (u i).property).le)
    R hg hr (fun i hi => ⟨‖B i‖,(hu' i).symm,norm_nonneg _,(he i hi).1⟩) h
  have hcard' : ϑ*m < (g.card:ℝ) := by
    have hh : (s.card:ℝ) ≤ 2*g.card := by exact_mod_cast hcard
    linarith
  have horth i (hi : i ∈ g) : ⟪W i,(u i).val⟫_ℝ = 0 := by
    have hj : 0 < ‖B i‖ := by
      have hpos := lt_of_lt_of_le (show 0 < η/2*‖R‖^2 from
        mul_pos (by positivity) (lt_of_lt_of_le (by positivity) hg)) (he i (hg' hi)).1
      by_contra! hnz
      have hz := le_antisymm hnz (norm_nonneg _)
      change 0 < (d:ℝ)*‖B i‖^2 at hpos
      simp [hz] at hpos
    have heq : ⟪W i,B i⟫_ℝ = 0 := ho _ _
    exact (mul_eq_zero.mp (show ‖B i‖ * ⟪W i,(u i).val⟫_ℝ = 0 by
      rw [← real_inner_smul_right,hu',heq])).resolve_left hj.ne'
  have hprob := late_hit g u y W ht hρ hp (by omega : 0 < 4*q) horth
    (fun i hi => le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hg')) (hg'' i hi))
    (fun i _ => hu (u i))
  refine (hit_minimum (lt_of_le_of_lt (by positivity) hcard') (by positivity) hp
    (Real.exp_pos _) (hp'.trans (mul_le_mul_of_nonneg_right hcard'.le hp.le)) hb).trans
    (hprob.trans (measureReal_mono ?_ (measure_ne_top _ _)))
  rintro w ⟨i,hi,hk,hv,hw⟩
  refine ⟨i,hg' hi,hk,(he i (hg' hi)).2.trans ?_⟩
  rw [adjoint_score,LinearMap.adjoint_inner_left,real_inner_comm]
  have hh := mul_le_mul_of_nonneg_right hv (norm_nonneg (B i))
  rw [mul_comm ⟪(u i).val,w.2.val⟫_ℝ ‖B i‖,← real_inner_smul_left,hu'] at hh
  change 0 ≤ ⟪S.toEuclideanLin (y i).val - B i,w.2.val⟫_ℝ at hw
  rw [inner_sub_left] at hw
  exact hh.trans (sub_nonneg.mp hw)

end CausalEraseGatesRaiseLinearAttentionRecall
