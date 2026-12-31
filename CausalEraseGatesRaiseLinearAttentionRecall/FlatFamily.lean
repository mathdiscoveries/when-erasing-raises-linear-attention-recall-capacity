/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.FlatRows

/-!
# A uniform tail bound over all flat coefficients for a fixed contraction
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
variable {r d m l : ℕ} [NeZero r]
local notation "V" => EuclideanSpace ℝ (Fin r)
local notation "E" => EuclideanSpace ℝ (Fin l)

theorem flat_family (hd : 0 < d) (hm : 0 < m)
    {y : Fin m → Direction d} (hy : ∀ x : Direction d,
      projectionEnergy y Finset.univ x.val ≤ 2*(m:ℝ))
    {T ζ : ℝ} (hT : 1 ≤ T) (hζ : ζ ∈ Set.Ioo (0:ℝ) 1)
    {X : E →L[ℝ] V} (hX : ‖X‖ ≤ 1)
    {θ : ℝ} (hθ : 0 < θ) (ht : 2*θ*(8*T^2/d/r) ≤ 1/2) {A : ℝ} (ha : 0 ≤ A) :
    (Measure.pi fun _ : Fin m => spherical r).real
      {x | ∃ a : FlatCoefficients m T, A < ‖flatRows y x X a.val‖} ≤
      ((T+ζ/2)/(ζ/2))^m *
        Real.exp (θ*((1+4*θ*(8*T^2/d/r))*((l:ℝ)/r)-((1-ζ)*A)^2)) := by
  let _ := spherical_probability r
  obtain ⟨s,hs,hc⟩ := flat_net hm hT hζ.1
  let B (a : FlatCoefficients m T) :=
    {x : Fin m → Direction r | ((1-ζ)*A)^2 ≤ ‖flatRows y x X a.val‖^2}
  refine (measureReal_mono (s₂ := ⋃ b ∈ s, B b) ?_ (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le s B).trans ?_)
  · rintro x ⟨a,h⟩
    by_contra hn
    apply h.not_ge
    refine flat_transfer (flatRows y x X) hT ⟨hζ.1.le,hζ.2⟩ hc ?_ a
    intro b hb
    by_contra! hh
    exact hn (Set.mem_iUnion₂.mpr ⟨b,hb,pow_le_pow_left₀
      (mul_nonneg (sub_nonneg.mpr hζ.2.le) ha) hh.le 2⟩)
  refine le_trans (b := ∑ _b ∈ s, Real.exp
    (θ*((1+4*θ*(8*T^2/d/r))*((l:ℝ)/r)-((1-ζ)*A)^2))) ?_ ?_
  · refine Finset.sum_le_sum fun b _ => ?_
    have hb (i) : |b.val i| ≤ 2*T/√m :=
      (b.property.2 i).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
    have hh := flat_tail hd hm hy hb (columns_bound hX) hθ ht (((1-ζ)*A)^2)
    unfold B
    simp_rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin l => EuclideanSpace ℝ (Fin d))]
    refine hh.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (sub_le_sub ?_ le_rfl) hθ.le))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left b.property.1
      (Nat.cast_nonneg (α := ℝ) l)).trans_eq (mul_one _)) (by positivity)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hs (by positivity)

end CausalEraseGatesRaiseLinearAttentionRecall
