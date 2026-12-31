/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.BatchScoreMeasurable
public import CausalEraseGatesRaiseLinearAttentionRecall.CorrectionScore

/-!
# Score estimate for a repair batch
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d m D : ℕ} [NeZero r] [NeZero d]
  (J : Finset (Fin m)) (L : Sample r d m → J → Direction r → Finset (Fin m))
  (hm : ∀ i j, MeasurableSet {p : Sample r d m × Direction r | j ∈ L p.1 i p.2})
  (hf : ∀ z z' : Sample r d m, (∀ i, (z' i).1 = (z i).1) →
    (∀ i ∉ J, (z' i).2 = (z i).2) → L z' = L z)
local notation "K" => (fun (z : Sample r d m) i => Prod.fst (z i))
local notation "V" => (fun (z : Sample r d m) i => Prod.snd (z i))
local notation "B" => (fun (z : Sample r d m) (i : J) => Prod.snd (z (Subtype.val i)))
local notation "G" => (fun z => listCorrection (K z) (L z) (B z))

variable (hl : ∀ z i t, (L z i t).card ≤ D)
  {N a : ℝ} (hn : ∀ z, (∑ i, ∑ j, (spherical r).real {t | j ∈ L z i t}) ≤ N)
  (hp : 0 < a)
include hm hf hl hn hp

variable (p : Fin m) {A q : ℝ} (ha : 0 ≤ A)
  (hq : ∀ z, (∑ i, (spherical r).real {t | p ∈ L z i t}) ≤ q)
include ha hq

/-- Score control on the event of low coherence and bounded incidence.
The correction term is one precisely for the matching selected entry. -/
theorem batch_score (l : Fin m)
    {R : ℝ} (hR : 0 ≤ R) (hu : R * (D*A) ≤ a/4)
    (hv : N * (R * (D*A))^2 + Fintype.card J * (2 * exp (-(r:ℝ)*R^2/2) * (D*A)^2) ≤
      (a/4)^2) (s : ℝ) (u : ℕ) :
    (sampleLaw r d m).real {z |
      (∀ j, p ≠ j → |⟪(K z p).val,(K z j).val⟫_ℝ| ≤ A) ∧
      (Finset.univ.filter fun i => p ∈ L z i (B z i)).card ≤ u ∧
      (∀ i : J, |⟪(V z l).val,(B z i).val⟫_ℝ - (if i.val = l then 1 else 0)| ≤ R) ∧
      a*s + 2*(D*A) + q + u*R ≤
        |⟪(V z l).val,(G z).toEuclideanLin (K z p).val⟫_ℝ -
          (∑ i : J, (if i.val = l then (1:ℝ) else 0) *
            (if p ∈ L z i (B z i) then 1 else 0))|} ≤
      (exp (1-s) + Fintype.card J * (2 * exp (-(r:ℝ)*R^2/2))) * exp (5/16) := by
  let _ := spherical_probability r
  let b (i : J) : ℝ := if i.val = l then 1 else 0
  refine batch_transfer J L hf (fun k v W M =>
    (∀ j, p ≠ j → |⟪(k p).val,(k j).val⟫_ℝ| ≤ A) ∧
    (Finset.univ.filter fun i => p ∈ W i).card ≤ u ∧
    (∀ i : J, |⟪(v l).val,(v i.val).val⟫_ℝ - b i| ≤ R) ∧
    a*s + 2*(D*A) + q + u*R ≤ |⟪(v l).val,M.toEuclideanLin (k p).val⟫_ℝ -
      (∑ i, b i * (if p ∈ W i then 1 else 0))|)
    ((batch_key_event (r := r) (d := d) p A).inter ((batch_count J L hm p u).inter
      ((batch_pole_event (r := r) (d := d) J l R).inter
        (measurableSet_le measurable_const ((continuous_abs : Continuous fun x : ℝ => |x|).measurable.comp ((batch_score_measurable J L hm l p).sub
          (batch_indicator_measurable J L hm l p))))))) (by positivity) ?_
  intro z
  let y (x : J → Direction r) := if hl' : l ∈ J then x ⟨l,hl'⟩ else V z l
  have hy : (∃ t, y = fun _ => t) ∨ (∃ j, y = fun x => x j) := by
    by_cases h : l ∈ J
    · exact .inr ⟨⟨l,h⟩,funext fun _ => dite_eq_left h⟩
    · exact .inl ⟨V z l,funext fun _ => dite_eq_right h⟩
  by_cases hk : ∀ j, p ≠ j → |⟪(K z p).val,(K z j).val⟫_ℝ| ≤ A
  · refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
      (correction_score (K z) (L z) (batch_frozen J L hm z) (hl z) p ha hk
        (hn z) (hq z) hp y b hy hR hu hv s u)
    rintro x ⟨_,hx,hb,he⟩
    refine ⟨hx,fun i => ?_,he⟩
    simpa only [dite_eq_left i.property] using hb i
  simp only [hk,false_and,Set.ofPred_false,measureReal_empty]
  positivity
end CausalEraseGatesRaiseLinearAttentionRecall
