/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.SignedCap
public import CausalEraseGatesRaiseLinearAttentionRecall.HitLower

/-!
# Crossing probability for a single independent late pair
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real



open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
variable {r d m q : ℕ} [NeZero r] [NeZero d]
local notation "V" => EuclideanSpace ℝ (Fin r)

theorem late_hit (s : Finset (Fin m)) (u : Fin m → Direction r)
    (y : Fin m → Direction d) (w : Fin m → V)
    {t ρ p : ℝ} (ht : 0 < t) (hρ : 0 < ρ) (hp : 0 < p) (hq : 0 < q)
    (hu : ∀ i ∈ s, ⟪w i,(u i).val⟫_ℝ = 0)
    (hr : ∀ i ∈ s, (s.filter fun j => ρ < ⟪(u i).val,(u j).val⟫_ℝ).card ≤ q)
    (hl : ∀ i ∈ s, 4*p ≤ (spherical r).real {x | t ≤ ⟪(u i).val,x.val⟫_ℝ}) :
    s.card*p/(q+s.card*Real.exp (-((r:ℝ)*t^2/(1+ρ)))/p) ≤
      ((spherical d).prod (spherical r)).real
        {z | ∃ i ∈ s, 0 ≤ ⟪(y i).val,z.1.val⟫_ℝ ∧ t ≤ ⟪(u i).val,z.2.val⟫_ℝ ∧
          0 ≤ ⟪w i,z.2.val⟫_ℝ} := by
  let _ := spherical_probability d
  let _ := spherical_probability r
  let K (i) := {k : Direction d | 0 ≤ ⟪(y i).val,k.val⟫_ℝ}
  let L (i) := {x : Direction r | t ≤ ⟪(u i).val,x.val⟫_ℝ ∧ 0 ≤ ⟪w i,x.val⟫_ℝ}
  let E (i) := K i ×ˢ L i
  have hm (i) : MeasurableSet (E i) := by
    apply MeasurableSet.prod
    · exact measurableSet_le measurable_const (by fun_prop)
    change MeasurableSet ({x : Direction r | t ≤ ⟪(u i).val,x.val⟫_ℝ} ∩
      {x | 0 ≤ ⟪w i,x.val⟫_ℝ})
    apply MeasurableSet.inter <;> exact measurableSet_le measurable_const (by fun_prop)
  refine le_trans (hit_lower (μ := (spherical d).prod (spherical r)) s E hm
    (fun i j => ρ < ⟪(u i).val,(u j).val⟫_ℝ) hr hp (Real.exp_pos _).le hq ?_ ?_)
    (measureReal_mono (by
      intro z hz
      obtain ⟨i,hi,he⟩ := Set.mem_iUnion₂.mp hz
      exact ⟨i,hi,he.1,he.2⟩) (measure_ne_top _ _))
  · intro i hi
    unfold E
    rw [measureReal_prod_prod]
    have hh := signed_cap _ _ (hu i hi) t
    have hL : 2*p ≤ (spherical r).real (L i) := (by linarith [hl i hi] :
      2*p ≤ (spherical r).real {x | t ≤ ⟪(u i).val,x.val⟫_ℝ}/2).trans hh
    exact (by ring : p = 1/2*(2*p)).le.trans
      (mul_le_mul (hemisphere (y i).val) hL (by positivity) measureReal_nonneg)
  intro i _ j _ hij
  let P := {x : Direction r | t ≤ ⟪(u i).val,x.val⟫_ℝ ∧ t ≤ ⟪(u j).val,x.val⟫_ℝ}
  refine (measureReal_mono (s₂ := Set.univ ×ˢ P)
    (fun _ h => ⟨trivial,h.1.2.1,h.2.2.1⟩) (measure_ne_top _ _)).trans ?_
  rw [measureReal_prod_prod,probReal_univ,one_mul]
  exact cap_pair _ _ hρ ht (le_of_not_gt hij)

end CausalEraseGatesRaiseLinearAttentionRecall
