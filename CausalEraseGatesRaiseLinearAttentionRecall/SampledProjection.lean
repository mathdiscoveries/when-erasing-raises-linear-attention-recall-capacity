/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.SampledPole

/-!
# Sparse projection tests with a sampled pole
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
variable {ι E : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {r : ℕ} [NeZero r]

/-- Projection on a value in the repair set, retaining the deterministic
cost of the resampled summand. -/
theorem sampled_projection (l : ι) {Y : ι → Direction r → E}
    (hm : ∀ i, Measurable (Y i)) {B R N a : ℝ} (hR : 0 ≤ R)
    (hb : ∀ i t, ‖Y i t‖ ≤ B)
    (hn : (∑ i, (spherical r).real {t | Y i t ≠ 0}) ≤ N)
    (ha : 0 < a) (hu : R * B ≤ a/4)
    (hv : N * (R * B)^2 + Fintype.card ι * (2 * exp (-(r:ℝ)*R^2/2) * B^2) ≤
      (a/4)^2) (s : ℝ) :
    let X (y : Direction r) (i : ι) (t : Direction r) := ⟪y.val,t.val⟫_ℝ • Y i t
    (Measure.pi fun _ : ι => spherical r).real
      {x | a*s + 2*B ≤ ‖∑ i, (X (x l) i (x i) - ∫ z, X (x l) i z ∂spherical r)‖} ≤
      (exp (1-s) + Fintype.card ι * (2 * exp (-(r:ℝ)*R^2/2))) * exp (5/16) := by
  intro X
  let _ := spherical_probability r
  refine sampled_pole (spherical r) l X (fun y i => ∫ z, X y i z ∂spherical r)
    ?_ ?_ (by positivity) (fun y => sparse_projection y hm hR hb hn ha hu hv s)
  · intro i
    have hX : Measurable (fun p : Direction r × Direction r => X p.1 i p.2) :=
      (show Continuous (fun p : Direction r × Direction r => ⟪p.1.val,p.2.val⟫_ℝ)
        by fun_prop).measurable.smul ((hm i).comp measurable_snd)
    have hi : Measurable (fun y => ∫ z, X y i z ∂spherical r) :=
      hX.stronglyMeasurable.integral_prod_right'.measurable
    have ev (j : ι) : Measurable (fun x : ι → Direction r => x j) := measurable_pi_apply j
    exact (hX.comp ((ev l).prodMk (ev i))).sub (hi.comp (ev l))
  · intro y i t
    have hh := abs_real_inner_le_norm y.val t.val
    rw [mem_sphere_zero_iff_norm.mp y.property,mem_sphere_zero_iff_norm.mp t.property,
      one_mul] at hh
    unfold X
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hh).trans (hb i t)
end CausalEraseGatesRaiseLinearAttentionRecall
