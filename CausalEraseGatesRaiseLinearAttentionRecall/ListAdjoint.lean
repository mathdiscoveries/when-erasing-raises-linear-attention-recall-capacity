/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.ListApply
public import CausalEraseGatesRaiseLinearAttentionRecall.SampledProjection

/-!
# Adjoint tests for sparse repairs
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

include hm hl in
/-- Lemma 3.1(3) for a fixed direction. -/
theorem list_adjoint (y : Direction r) {N R a : ℝ}
    (hn : (∑ i, ∑ j, (spherical r).real {t | j ∈ L i t}) ≤ N)
    (hR : 0 ≤ R) (ha : 0 < a) (hu : R * D ≤ a/4)
    (hv : N * (R * D)^2 + Fintype.card ι * (2 * exp (-(r:ℝ)*R^2/2) * (D:ℝ)^2) ≤
      (a/4)^2) (s : ℝ) :
    let H (i : ι) (t : Direction r) := ∑ j ∈ L i t, (k j).val
    let Y (i : ι) (t : Direction r) := vecMulVec t.val (H i t).ofLp
    let G (x : ι → Direction r) := ∑ i, (Y i (x i) - ∫ t, Y i t ∂spherical r)
    (Measure.pi fun _ : ι => spherical r).real
      {x | a*s ≤ ‖((G x)ᵀ).toEuclideanLin y.val‖} ≤
      (exp (1-s) + Fintype.card ι * (2 * exp (-(r:ℝ)*R^2/2))) * exp (5/16) := by
  intro H Y G
  let _ := spherical_probability r
  have he (x : ι → Direction r) (y : Direction r) :
      ((G x)ᵀ).toEuclideanLin y.val = ∑ i, (⟪y.val,(x i).val⟫_ℝ • H i (x i) -
        ∫ t : Direction r, ⟪y.val,t.val⟫_ℝ • H i t ∂spherical r) :=
    list_transpose k L hm hl y x
  simp_rw [he]
  have hs := list_support (spherical r) L (Y := H) (fun i t ht => by simp [H,ht]) hn
  exact sparse_projection y (Y := H) (list_measurable L hm fun j => (k j).val) hR
    (fun i t => list_norm k _ (hl i t)) hs ha hu hv s

include hm hl in
/-- Lemma 3.1(3) at a pole from the same batch. -/
theorem list_sampled_adjoint (l : ι) {N R a : ℝ}
    (hn : (∑ i, ∑ j, (spherical r).real {t | j ∈ L i t}) ≤ N)
    (hR : 0 ≤ R) (ha : 0 < a) (hu : R * D ≤ a/4)
    (hv : N * (R * D)^2 + Fintype.card ι * (2 * exp (-(r:ℝ)*R^2/2) * (D:ℝ)^2) ≤
      (a/4)^2) (s : ℝ) :
    let H (i : ι) (t : Direction r) := ∑ j ∈ L i t, (k j).val
    let Y (i : ι) (t : Direction r) := vecMulVec t.val (H i t).ofLp
    let G (x : ι → Direction r) := ∑ i, (Y i (x i) - ∫ t, Y i t ∂spherical r)
    (Measure.pi fun _ : ι => spherical r).real
      {x | a*s + 2*D ≤ ‖((G x)ᵀ).toEuclideanLin (x l).val‖} ≤
      (exp (1-s) + Fintype.card ι * (2 * exp (-(r:ℝ)*R^2/2))) * exp (5/16) := by
  intro H Y G
  let _ := spherical_probability r
  have he (x : ι → Direction r) (y : Direction r) :
      ((G x)ᵀ).toEuclideanLin y.val = ∑ i, (⟪y.val,(x i).val⟫_ℝ • H i (x i) -
        ∫ t : Direction r, ⟪y.val,t.val⟫_ℝ • H i t ∂spherical r) :=
    list_transpose k L hm hl y x
  simp_rw [he]
  have hs := list_support (spherical r) L (Y := H) (fun i t ht => by simp [H,ht]) hn
  exact sampled_projection l (Y := H) (list_measurable L hm fun j => (k j).val) hR
    (fun i t => list_norm k _ (hl i t)) hs ha hu hv s

end CausalEraseGatesRaiseLinearAttentionRecall
