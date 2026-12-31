/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.CrossingPair

/-!
# Conditional crossing in a finite independent window for a fixed prefix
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

theorem crossing_window (y : Fin m → Direction d) (x : Fin m → Direction r)
    (S : A) (hf : 0 < ‖S‖) (hm : 0 < m)
    (hlr : l ≤ r) (hlu : (l:ℝ) ≤ κ*(min r d:ℕ))
    (hϑ : 0 < ϑ) (hϑ' : ϑ ≤ 1/200) (ha : 0 < a) (ha' : a ≤ 1)
    (hη : 0 < η) (hη' : η ≤ 1/12)
    {H : ℝ} (hH : 0 ≤ H) (hH' : H ≤ η*√a/8)
    (hflat : (y,x) ∉ flatFailure r d m (2/√ϑ/√a) H κ)
    (hx : ∀ v : Direction r, projectionEnergy x Finset.univ v.val ≤ 2*m)
    (hy : ∀ v : Direction d, projectionEnergy y Finset.univ v.val ≤ 2*m)
    (hy' : ∀ s : Finset (Fin m), (1-4*ϑ)*m ≤ (s.card:ℝ) →
      ∀ v : Direction d, (1-η)*m ≤ projectionEnergy y s v.val)
    (hz : z^2 ≤ a*‖S‖^2/m) (hz' : (1+1/η)*z^2 ≤ η*(a*‖S‖^2)/m)
    (ht : t = √((1+6*η)*d/m))
    (hv : ∀ v : Direction r, 2*P ≤ (spherical r).real
      {w | √(45*a*d/m) ≤ ⟪v.val,w.val⟫_ℝ})
    (hq : 0 < q) (hn : n = min r d) (hn' : 0 < n)
    (hc : 0 < c) (hρ : 0 < ρ) (hκ : 0 < κ)
    (hc' : c^2 ≤ ρ^2*η*a*κ/4) (hl : κ*n/2 ≤ l)
    (h : ∀ (f : Fin m → Fin (m/q+1)) (Y : U →L[ℝ] K), ‖Y‖ ≤ 1 →
      ∀ v : Fin (m/q+1) → U, ‖v‖ ≤ 1 →
      ∑ j, ⟪Y (v (f j)),(y j).val⟫_ℝ ≤ 4*(m*(ϑ*c/16*√((n:ℝ)/d))))
    (hp : 0 < p) (hp' : 2*P*((4*q:ℕ):ℝ) ≤ ϑ*m*p)
    (hb : 2*P*Real.exp (-((r:ℝ)*t^2/(1+ρ))) ≤ p^2)
    (hu : ∀ u : Direction r, 4*p ≤ (spherical r).real {x | t ≤ ⟪u.val,x.val⟫_ℝ})
    {N : ℕ} (J : Finset (Fin N)) :
    (sampleLaw r d N).real {w | ¬ ∃ i : Fin m,
      |(x i).val ⬝ᵥ (S *ᵥ (y i).val)| ≤ 2/√ϑ*‖S‖/√m ∧
      (r:ℝ)*(∑ b, (Sᵀ *ᵥ (x i).val) b ^ 2) ≤ 2*‖S‖^2/ϑ ∧
      ∃ j ∈ J, 0 ≤ ⟪(y i).val,(w j).1.val⟫_ℝ ∧
        (x i).val ⬝ᵥ (S *ᵥ (y i).val) + z ≤ (w j).2.val ⬝ᵥ (S *ᵥ (y i).val)} ≤
      Real.exp (-(J.card:ℝ)*P) := by
  let _ := spherical_probability d
  let _ := spherical_probability r
  obtain ⟨s,hs,hP⟩ := crossing_pair y x S hf hm hlr hlu hϑ hϑ' ha ha' hη hη' hH hH'
    hflat hx hy hy' hz hz' ht hv hq hn hn' hc hρ hκ hc' hl h hp hp' hb hu
  unfold sampleLaw
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (all_miss ((spherical d).prod (spherical r)) J ?_ hP)
  · intro w hw j hj hj'
    obtain ⟨i,hi,hk,hv'⟩ := hj'
    exact hw ⟨i,(hs i hi).1,(hs i hi).2,j,hj,hk,hv'⟩
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro i
  by_cases hi : i ∈ s
  swap
  · simp [hi]
  simp only [hi,true_and]
  rw [Set.ofPred_and]
  apply MeasurableSet.inter
  · exact measurableSet_le measurable_const (by fun_prop)
  apply measurableSet_le measurable_const
  unfold dotProduct
  fun_prop

end CausalEraseGatesRaiseLinearAttentionRecall
