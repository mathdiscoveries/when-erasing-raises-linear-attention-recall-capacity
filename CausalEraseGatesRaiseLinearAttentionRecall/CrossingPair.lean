/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.ManyCaps

/-!
# Single-pair crossing under the uniform old-sample bounds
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

theorem crossing_pair (y : Fin m → Direction d) (x : Fin m → Direction r)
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
    (hu : ∀ u : Direction r, 4*p ≤ (spherical r).real {x | t ≤ ⟪u.val,x.val⟫_ℝ}) :
    ∃ s : Finset (Fin m),
      (∀ i ∈ s, |(x i).val ⬝ᵥ (S *ᵥ (y i).val)| ≤ 2/√ϑ*‖S‖/√m ∧
        (r:ℝ)*(∑ b, (Sᵀ *ᵥ (x i).val) b ^ 2) ≤ 2*‖S‖^2/ϑ) ∧
      P ≤ ((spherical d).prod (spherical r)).real
        {w | ∃ i ∈ s, 0 ≤ ⟪(y i).val,w.1.val⟫_ℝ ∧
          (x i).val ⬝ᵥ (S *ᵥ (y i).val) + z ≤ w.2.val ⬝ᵥ (S *ᵥ (y i).val)} := by
  let _ := spherical_probability d
  let _ := spherical_probability r
  have hl' : 0 < l := Nat.cast_pos (α := ℝ) |>.mp (lt_of_lt_of_le (by positivity) hl)
  obtain ⟨R,hr,ho,s,hs,hs',hs''⟩ := old_selection hm hl' hlr hlu hϑ hϑ' ha ha'
    hη hη' hH hH' hflat hx hy hy' S hf
  refine ⟨s,hs',?_⟩
  let β (i : Fin m) := (x i).val ⬝ᵥ (S *ᵥ (y i).val)
  rcases lt_or_ge ‖R‖ (√a*‖S‖) with hR | hR
  · have hm' : (1-4*ϑ)*m ≤ (s.card:ℝ) := by linarith [show 0 ≤ ϑ*m by positivity]
    obtain ⟨i,hi,hb'⟩ := (hs'' s (Finset.Subset.refl s) hm').2 hR
    rw [readout_energy] at hb'
    have hh := (small_crossing hm ha hf hz hb').2
    rw [cap_rescale (by positivity) (norm_nonneg _)] at hh
    exact (single_cap (y i) S hv ((add_le_add_left (le_max_left _ _) z).trans hh)).trans
      (measureReal_mono (fun _ hw => ⟨i,hi,hw⟩) (measure_ne_top _ _))
  have hg : a*‖S‖^2 ≤ ‖R‖^2 := by
    simpa only [mul_pow,Real.sq_sqrt ha.le] using pow_le_pow_left₀ (by positivity) hR 2
  have hgap : (1+1/η)*z^2 ≤ η*‖R‖^2/m := hz'.trans (by gcongr)
  let D (i : Fin m) := (max (β i) 0)^2 ≤
    (1+3*η)*((d:ℝ)*∑ b, (R *ᵥ (y i).val) b ^ 2)/m-η*‖R‖^2/m
  classical
  have hm' := many_chosen hs D (fun t hts htm => (hs'' t hts htm).1 hR)
  have hd : 0 < d := NeZero.pos d
  have ht' : 0 < t := ht.symm ▸ (by positivity : 0 < √((1+6*η)*d/m))
  have he : ∀ i ∈ s.filter D, η/2*‖R‖^2 ≤ (d:ℝ)*‖R.toEuclideanLin (y i).val‖^2 ∧
      β i + z ≤ t*‖R.toEuclideanLin (y i).val‖ := by
    intro i hi
    have hD := (Finset.mem_filter.mp hi).2
    unfold D at hD
    rw [readout_energy] at hD
    obtain ⟨he,hb'⟩ := large_crossing hm hη hη' hgap hD
    rw [cap_rescale (by positivity) (norm_nonneg _),← ht] at hb'
    exact ⟨he,(add_le_add_left (le_max_left _ _) z).trans hb'⟩
  refine (many_caps y S R hf hη ha hϑ hg hr ho _ hm' β ht' he hq hn hn' hc hρ hκ
    hc' hl h hp hp' hb hu).trans (measureReal_mono ?_ (measure_ne_top _ _))
  rintro w ⟨i,hi,hw⟩
  exact ⟨i,(Finset.mem_filter.mp hi).1,hw⟩

end CausalEraseGatesRaiseLinearAttentionRecall
