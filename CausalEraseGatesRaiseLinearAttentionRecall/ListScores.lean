/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.ListScoreError
public import CausalEraseGatesRaiseLinearAttentionRecall.SampledProjection

/-!
# High-probability score bounds for list corrections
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
/-- Lemma 3.1(1) with a fixed test value. -/
theorem list_score (y : Direction r) {q N R a : ℝ}
    (hn : (∑ i, ∑ j, (spherical r).real {t | j ∈ L i t}) ≤ N)
    (hq : (∑ i, ∑ j, (spherical r).real {t | j ∈ L i t} * c j) ≤ q)
    (hR : 0 ≤ R) (hp : 0 < a) (hu : R * (D*A) ≤ a/4)
    (hv : N * (R * (D*A))^2 + Fintype.card ι * (2 * exp (-(r:ℝ)*R^2/2) * (D*A)^2) ≤
      (a/4)^2) (s : ℝ) :
    let H (i : ι) (t : Direction r) := ∑ j ∈ L i t, (k j).val
    let Y (i : ι) (t : Direction r) := vecMulVec t.val (H i t).ofLp
    let G (x : ι → Direction r) := ∑ i, (Y i (x i) - ∫ t, Y i t ∂spherical r)
    let χ (i : ι) (t : Direction r) := ∑ j ∈ L i t, c j
    (Measure.pi fun _ : ι => spherical r).real
      {x | a*s + q ≤ |⟪y.val,(G x).toEuclideanLin z.val⟫_ℝ -
        (∑ i, ⟪y.val,(x i).val⟫_ℝ * χ i (x i))|} ≤
      (exp (1-s) + Fintype.card ι * (2 * exp (-(r:ℝ)*R^2/2))) * exp (5/16) := by
  intro H Y G χ
  let _ := spherical_probability r
  let W (i : ι) (t : Direction r) := ⟪z.val,H i t⟫_ℝ - χ i t
  have hb (i t) : ‖W i t‖ ≤ D*A := by
    rw [Real.norm_eq_abs]
    exact list_residual k z c _ (hl i t) ha hz
  have hs := list_support (spherical r) L (Y := W) (fun i t ht => by simp [W,H,χ,ht]) hn
  have hp' := sparse_projection y (Y := W) (residual_measurable k L hm c z) hR hb hs hp hu hv s
  refine (measureReal_mono ?_).trans hp'
  intro x hx
  rw [Set.mem_ofPred_eq] at hx ⊢
  exact le_of_add_le_add_right (hx.trans (list_score_error k L hm hl c hc z ha hz hq x y))

include hm hl hc ha hz in
/-- Lemma 3.1(1) at a value in the repair batch. -/
theorem list_sampled_score (l : ι) {q N R a : ℝ}
    (hn : (∑ i, ∑ j, (spherical r).real {t | j ∈ L i t}) ≤ N)
    (hq : (∑ i, ∑ j, (spherical r).real {t | j ∈ L i t} * c j) ≤ q)
    (hR : 0 ≤ R) (hp : 0 < a) (hu : R * (D*A) ≤ a/4)
    (hv : N * (R * (D*A))^2 + Fintype.card ι * (2 * exp (-(r:ℝ)*R^2/2) * (D*A)^2) ≤
      (a/4)^2) (s : ℝ) :
    let H (i : ι) (t : Direction r) := ∑ j ∈ L i t, (k j).val
    let Y (i : ι) (t : Direction r) := vecMulVec t.val (H i t).ofLp
    let G (x : ι → Direction r) := ∑ i, (Y i (x i) - ∫ t, Y i t ∂spherical r)
    let χ (i : ι) (t : Direction r) := ∑ j ∈ L i t, c j
    (Measure.pi fun _ : ι => spherical r).real
      {x | a*s + 2*(D*A) + q ≤ |⟪(x l).val,(G x).toEuclideanLin z.val⟫_ℝ -
        (∑ i, ⟪(x l).val,(x i).val⟫_ℝ * χ i (x i))|} ≤
      (exp (1-s) + Fintype.card ι * (2 * exp (-(r:ℝ)*R^2/2))) * exp (5/16) := by
  intro H Y G χ
  let _ := spherical_probability r
  let W (i : ι) (t : Direction r) := ⟪z.val,H i t⟫_ℝ - χ i t
  have hb (i t) : ‖W i t‖ ≤ D*A := by
    rw [Real.norm_eq_abs]
    exact list_residual k z c _ (hl i t) ha hz
  have hs := list_support (spherical r) L (Y := W) (fun i t ht => by simp [W,H,χ,ht]) hn
  have hp' := sampled_projection l (Y := W) (residual_measurable k L hm c z) hR hb hs hp hu hv s
  refine (measureReal_mono ?_).trans hp'
  intro x hx
  rw [Set.mem_ofPred_eq] at hx ⊢
  exact le_of_add_le_add_right (hx.trans (list_score_error k L hm hl c hc z ha hz hq x (x l)))

end CausalEraseGatesRaiseLinearAttentionRecall
