/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.CarriedMean
public import CausalEraseGatesRaiseLinearAttentionRecall.SampledProjection

/-!
# Row and scalar concentration with carried keys
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
variable {ι E : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {r : ℕ} [NeZero r] {a R B : ℝ}

/-- After conditioning on keys the pole in a row or score test may
be a fixed value or a member of the fresh batch. -/
theorem carried_projection (k : ι → E) (hk : ∀ i, ‖k i‖ ≤ B)
    (y : (ι → Direction r) → Direction r)
    (hy : (∃ v, ∀ x, y x = v) ∨ (∃ i, ∀ x, y x = x i))
    (hB : 0 ≤ B) (hR : 0 ≤ R) (ha : 0 < a) (hu : R*B ≤ a/4)
    (hv : Fintype.card ι * (R*B)^2 +
      Fintype.card ι * (2*exp (-(r:ℝ)*R^2/2)*B^2) ≤ (a/4)^2) (s : ℝ) :
    (Measure.pi fun _ : ι => spherical r).real
      {x | a*s + 2*B ≤ ‖∑ i, ⟪(y x).val,(x i).val⟫_ℝ • k i‖} ≤
      (exp (1-s) + Fintype.card ι * (2*exp (-(r:ℝ)*R^2/2))) * exp (5/16) := by
  let _ := spherical_probability r
  let Y (i : ι) (_ : Direction r) := k i
  have hm (i) : Measurable (Y i) := measurable_const
  have hb (i t) : ‖Y i t‖ ≤ B := hk i
  rcases hy with ⟨v,h⟩ | ⟨l,h⟩
  · have hh := sparse_projection v hm hR hb (carried_support Y) ha hu hv s
    simp only [Y,carried_projection_mean,sub_zero] at hh
    refine (measureReal_mono ?_).trans hh
    intro x hx
    rw [Set.mem_ofPred_eq,h] at hx
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ 2*B)).trans hx
  have hh := sampled_projection l hm hR hb (carried_support Y) ha hu hv s
  simp only [Y,carried_projection_mean,sub_zero] at hh
  simp only [h]
  exact hh
end CausalEraseGatesRaiseLinearAttentionRecall
