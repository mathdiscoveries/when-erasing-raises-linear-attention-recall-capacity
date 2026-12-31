/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.KeyBound

/-!
# A finite tail bound for flat coefficients and a fixed contraction
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
variable {r d m l : ℕ} [NeZero r]
local notation "V" => EuclideanSpace ℝ (Fin r)

theorem flat_tail (hd : 0 < d) (hm : 0 < m)
    {y : Fin m → Direction d} (hy : ∀ x : Direction d,
      projectionEnergy y Finset.univ x.val ≤ 2*(m:ℝ))
    {T : ℝ} {a : Fin m → ℝ} (ha : ∀ i, |a i| ≤ 2*T/√m)
    {X : Fin l → V} (hX : ∀ c : Fin l → ℝ, ‖∑ b, c b • X b‖^2 ≤ ∑ b, (c b)^2)
    {θ : ℝ} (hθ : 0 < θ) (ht : 2*θ*(8*T^2/d/r) ≤ 1/2) (s : ℝ) :
    (Measure.pi fun _ : Fin m => spherical r).real
      {x | s ≤ ∑ b, ‖∑ i, (a i*⟪X b,(x i).val⟫_ℝ) • (y i).val‖^2} ≤
      Real.exp (θ*((1+4*θ*(8*T^2/d/r))*((l:ℝ)*((∑ i, (a i)^2)/r))-s)) := by
  let _ := spherical_probability r
  obtain ⟨e,w,hw,hs,he⟩ := key_basis y a
  let A (i : Fin m) (k : Fin d) := a i*⟪e k,(y i).val⟫_ℝ
  let v (j : Fin l × Fin d) := w j.2/(r:ℝ)
  let z (j : Fin l × Fin d) (x : Fin m → Direction r) :=
    ∑ i, A i j.2*⟪X j.1,(x i).val⟫_ℝ
  have hv (j) : v j ∈ Set.Icc 0 (8*T^2/d/r) := by
    unfold v
    rw [hw]
    exact ⟨div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity),
      div_le_div_of_nonneg_right (key_bound hd hm hy ha e _) (by positivity)⟩
  have hA (c : Fin d → ℝ) : ∑ i, (∑ k, c k*A i k)^2 ≤ ∑ k, w k*(c k)^2 := (he c).le
  have h := gaussian_tail (z := z) (by intro j; unfold z; fun_prop)
    hv hθ ht (projected_linear hX hA) s
  have hv' : ∑ j, v j = (l:ℝ)*((∑ i, (a i)^2)/r) := by
    unfold v
    rw [Fintype.sum_prod_type]
    simp only [← Finset.sum_div,hs,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    ring
  rw [hv'] at h
  unfold z A at h
  simp_rw [projected_length] at h
  exact h

end CausalEraseGatesRaiseLinearAttentionRecall
