/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.LinearDeviation

/-!
# Reflection and intersection bounds for spherical caps
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
variable {r : ℕ} [NeZero r]
local notation "V" => EuclideanSpace ℝ (Fin r)

theorem signed_cap (u w : V) (h : ⟪w,u⟫_ℝ = 0) (t : ℝ) :
    (spherical r).real {x | t ≤ ⟪u,x.val⟫_ℝ}/2 ≤
      (spherical r).real {x | t ≤ ⟪u,x.val⟫_ℝ ∧ 0 ≤ ⟪w,x.val⟫_ℝ} := by
  let _ := spherical_probability r
  let U := Submodule.reflection (ℝ ∙ w)ᗮ
  have hu : U u = u := Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr h)
  have hw : U (-w) = w := by
    rw [map_neg,show U w = -w from Submodule.reflection_orthogonalComplement_singleton_eq_neg w,
      neg_neg]
  let g : Direction r → Direction r := fun x =>
    ⟨U x.val,mem_sphere_zero_iff_norm.mpr
      ((U.norm_map _).trans (mem_sphere_zero_iff_norm.mp x.property))⟩
  have hg := angular_invariance U g (fun _ => rfl)
  let E := {x : Direction r | t ≤ ⟪u,x.val⟫_ℝ ∧ 0 ≤ ⟪w,x.val⟫_ℝ}
  have he : MeasurableSet E := by
    change MeasurableSet ({x : Direction r | t ≤ ⟪u,x.val⟫_ℝ} ∩ {x | 0 ≤ ⟪w,x.val⟫_ℝ})
    apply MeasurableSet.inter <;> exact measurableSet_le measurable_const (by fun_prop)
  have hm : (spherical r).real (g ⁻¹' E) = (spherical r).real E := by
    rw [measureReal_def,← Measure.map_apply hg.measurable he,hg.map_eq,measureReal_def]
  refine (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    ((measureReal_mono (s₂ := E ∪ g ⁻¹' E) ?_ (measure_ne_top _ _)).trans
      ((measureReal_union_le _ _).trans_eq (by rw [hm,mul_two])))
  intro x hx
  rcases le_total 0 ⟪w,x.val⟫_ℝ with h'|h'
  · exact .inl ⟨hx,h'⟩
  right
  change t ≤ ⟪u,U x.val⟫_ℝ ∧ 0 ≤ ⟪w,U x.val⟫_ℝ
  have ha := U.inner_map_map u x.val
  have hb := U.inner_map_map (-w) x.val
  rw [hu] at ha
  rw [hw,inner_neg_left] at hb
  rw [ha,hb]
  exact ⟨hx,neg_nonneg.mpr h'⟩

theorem hemisphere (w : V) :
    1/2 ≤ (spherical r).real {x | 0 ≤ ⟪w,x.val⟫_ℝ} := by
  let _ := spherical_probability r
  simpa using signed_cap 0 w (by simp) 0

theorem cap_pair (u v : Direction r) {ρ t : ℝ} (hρ : 0 < ρ)
    (ht : 0 < t) (h : ⟪u.val,v.val⟫_ℝ ≤ ρ) :
    (spherical r).real {x | t ≤ ⟪u.val,x.val⟫_ℝ ∧ t ≤ ⟪v.val,x.val⟫_ℝ} ≤
      Real.exp (-((r:ℝ)*t^2/(1+ρ))) := by
  let _ := spherical_probability r
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (deviation_upper (u.val+v.val) (by positivity : 0 < 2*t) ?_)
  · rintro x ⟨hu,hv⟩
    rw [Set.mem_ofPred_eq,inner_add_left]
    linarith
  have hn : ‖u.val+v.val‖^2 ≤ 2*(1+ρ) := by
    rw [← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,inner_add_right,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.mp u.property,mem_sphere_zero_iff_norm.mp v.property,
      real_inner_comm u.val]
    linarith
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn
    (show (0:ℝ) ≤ 2 by norm_num)) (by positivity : 0 ≤ (r:ℝ)*t^2/(1+ρ))).trans_eq ?_
  field_simp

end CausalEraseGatesRaiseLinearAttentionRecall
