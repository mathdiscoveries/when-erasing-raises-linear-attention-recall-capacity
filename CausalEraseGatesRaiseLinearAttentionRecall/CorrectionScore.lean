/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.KeyIndicator
public import CausalEraseGatesRaiseLinearAttentionRecall.ListScores

/-!
# Extracting the selected score in a repair batch
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {r d m D : ℕ} (k : Fin m → Direction d)
  (L : ι → Direction r → Finset (Fin m))
  [NeZero r] (hm : ∀ i j, MeasurableSet {t | j ∈ L i t}) (hl : ∀ i t, (L i t).card ≤ D)
  (p : Fin m) {A : ℝ} (ha : 0 ≤ A) (hk : ∀ j, p ≠ j → |⟪(k p).val,(k j).val⟫_ℝ| ≤ A)
  {q N a : ℝ} (hn : (∑ i, ∑ j, (spherical r).real {t | j ∈ L i t}) ≤ N)
  (hq : (∑ i, (spherical r).real {t | p ∈ L i t}) ≤ q)
  (hp : 0 < a)

include hm hl ha hk hn hq hp

/-- Use the same threshold for an external pole and a sampled one.
The vector b records where a self inner product is to be kept. -/
theorem correction_score (y : (ι → Direction r) → Direction r) (b : ι → ℝ)
    (hy : (∃ t, y = fun _ => t) ∨ (∃ l, y = fun x => x l))
    {R : ℝ} (hR : 0 ≤ R) (hu : R * (D*A) ≤ a/4)
    (hv : N * (R * (D*A))^2 + Fintype.card ι * (2 * exp (-(r:ℝ)*R^2/2) * (D*A)^2) ≤
      (a/4)^2) (s : ℝ) (u : ℕ) :
    (Measure.pi fun _ : ι => spherical r).real
      {x | (Finset.univ.filter fun i => p ∈ L i (x i)).card ≤ u ∧
        (∀ i, |⟪(y x).val,(x i).val⟫_ℝ - b i| ≤ R) ∧
        a*s + 2*(D*A) + q + u * R ≤
          |⟪(y x).val,(listCorrection k L x).toEuclideanLin (k p).val⟫_ℝ -
            (∑ i, b i * (if p ∈ L i (x i) then 1 else 0))|} ≤
      (exp (1-s) + Fintype.card ι * (2 * exp (-(r:ℝ)*R^2/2))) * exp (5/16) := by
  let _ := spherical_probability r
  let c := fun j => if j = p then (1:ℝ) else 0
  have hc (j) : 0 ≤ c j := by unfold c; split <;> norm_num
  have hq' : (∑ i, ∑ j, (spherical r).real {t | j ∈ L i t} * c j) ≤ q :=
    (indicator_budget L p).trans_le hq
  let z (x : ι → Direction r) :=
    ∑ i, ⟪(y x).val,(x i).val⟫_ℝ * (∑ j ∈ L i (x i), c j)
  let f (x : ι → Direction r) :=
    ⟪(y x).val,(listCorrection k L x).toEuclideanLin (k p).val⟫_ℝ
  apply le_trans (b := (Measure.pi fun _ : ι => spherical r).real
    {x | a*s + 2*(D*A) + q ≤ |f x - z x|})
  · refine measureReal_mono ?_ (measure_ne_top _ _)
    rintro x ⟨hx,hb,he⟩
    let w := ∑ i, b i * (if p ∈ L i (x i) then 1 else 0)
    have h1 : |z x - w| ≤ u * R := indicator_error L x p (y x) b hR hb hx
    exact le_of_add_le_add_right (he.trans ((abs_sub_le (f x) (z x) w).trans
      (add_le_add le_rfl h1)))
  rcases hy with ⟨t,rfl⟩|⟨l,rfl⟩
  · refine (measureReal_mono ?_).trans
      (list_score k L hm hl c hc (k p) ha (indicator_key k p ha hk) t hn hq' hR hp hu hv s)
    intro x hx
    exact le_trans (add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl)
      (show a*s + 2*(D*A) + q ≤ |f x - z x| from hx)
  · exact list_sampled_score k L hm hl c hc (k p) ha (indicator_key k p ha hk) l
      hn hq' hR hp hu hv s
end CausalEraseGatesRaiseLinearAttentionRecall
