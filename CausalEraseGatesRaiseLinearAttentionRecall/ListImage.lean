/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.ResidualDecomposition

/-!
# Concentration for the direct repair image
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {r d m D : ℕ} [NeZero r]
  (k : Fin m → Direction d) (L : ι → Direction r → Finset (Fin m))
  (hm : ∀ i j, MeasurableSet {t | j ∈ L i t}) (hl : ∀ i t, (L i t).card ≤ D)
  (c : Fin m → ℝ) (hc : ∀ j, 0 ≤ c j)
  (z : Direction d) {A : ℝ} (ha : 0 ≤ A)
  (hz : ∀ j, |⟪z.val,(k j).val⟫_ℝ - c j| ≤ A)


include hm hl hc ha hz in
/-- Lemma 3.1(2) with an explicit allowance for the distinguished keys. -/
theorem list_image {q a N : ℝ}
    (hn : (∑ i, ∑ j, (spherical r).real {t | j ∈ L i t}) ≤ N)
    (hq : (∑ i, ∑ j, (spherical r).real {t | j ∈ L i t} * c j) ≤ q)
    (hp : 0 < a) (hu : D*A ≤ a/4) (hv : N*(D*A)^2 ≤ (a/4)^2) (s : ℝ) :
    let H (i : ι) (t : Direction r) := ∑ j ∈ L i t, (k j).val
    let Y (i : ι) (t : Direction r) := vecMulVec t.val (H i t).ofLp
    let G (x : ι → Direction r) := ∑ i, (Y i (x i) - ∫ t, Y i t ∂spherical r)
    let χ (i : ι) (t : Direction r) := ∑ j ∈ L i t, c j
    (Measure.pi fun _ : ι => spherical r).real
      {x | a*s + q + (∑ i, χ i (x i)) ≤ ‖(G x).toEuclideanLin z.val‖} ≤
      exp (1-s) * exp (5/16) := by
  intro H Y G χ
  let _ := spherical_probability r
  let V (i : ι) (t : Direction r) := (⟪z.val,H i t⟫_ℝ - χ i t) • t.val
  have hm' (i) : Measurable (V i) :=
    (residual_measurable k L hm c z i).smul measurable_subtype_coe
  have hb (i t) : ‖V i t‖ ≤ D*A := by
    unfold V
    rw [norm_smul,mem_sphere_zero_iff_norm.mp t.property,mul_one,Real.norm_eq_abs]
    exact list_residual k z c _ (hl i t) ha hz
  have hs := list_support (spherical r) L (Y := V) (fun i t ht => by simp [V,H,χ,ht]) hn
  refine (measureReal_mono ?_).trans (bounded_sparse (spherical r) hm' hb hs hp hu hv s)
  intro x hx
  rw [Set.mem_ofPred_eq] at hx ⊢
  let u := ∑ i, χ i (x i) • (x i).val
  let w := ∑ i, (V i (x i) - ∫ t, V i t ∂spherical r)
  have he : ∃ b : EuclideanSpace ℝ (Fin r), ‖b‖ ≤ q ∧
      (G x).toEuclideanLin z.val - u = w - b :=
    residual_decomposition k L hm hl c hc z ha hz hq x
  obtain ⟨b,hb',he⟩ := he
  have ht : ‖u‖ ≤ ∑ i, χ i (x i) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul,mem_sphere_zero_iff_norm.mp (x i).property,mul_one,Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ χ i (x i) from Finset.sum_nonneg fun _ _ => hc _)]
  rw [sub_eq_iff_eq_add.mp he] at hx
  change a*s ≤ ‖w‖
  linarith [norm_add_le (w - b) u,norm_sub_le w b]

end CausalEraseGatesRaiseLinearAttentionRecall
