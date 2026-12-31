/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.SparseConcentration
public import CausalEraseGatesRaiseLinearAttentionRecall.PairTail

/-!
# Fixed-pole projection tests for sparse corrections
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

/-- Scalar and adjoint tests with a fixed pole. The sparse coefficient can
depend on the direction being projected. -/
theorem sparse_projection (y : Direction r) {Y : ι → Direction r → E}
    (hm : ∀ i, Measurable (Y i)) {B R N a : ℝ} (hR : 0 ≤ R)
    (hb : ∀ i t, ‖Y i t‖ ≤ B)
    (hn : (∑ i, (spherical r).real {t | Y i t ≠ 0}) ≤ N)
    (ha : 0 < a) (hu : R * B ≤ a/4)
    (hv : N * (R * B)^2 + Fintype.card ι * (2 * exp (-(r:ℝ)*R^2/2) * B^2) ≤
      (a/4)^2) (s : ℝ) :
    let X (i : ι) (t : Direction r) := ⟪y.val,t.val⟫_ℝ • Y i t
    (Measure.pi fun _ : ι => spherical r).real
      {x | a*s ≤ ‖∑ i, (X i (x i) - ∫ z, X i z ∂spherical r)‖} ≤
      (exp (1-s) + Fintype.card ι * (2 * exp (-(r:ℝ)*R^2/2))) * exp (5/16) := by
  intro X
  let _ := spherical_probability r
  have hX (i) : Measurable (X i) :=
    (show Continuous (fun t : Direction r => ⟪y.val,t.val⟫_ℝ) by fun_prop).measurable.smul (hm i)
  refine sparse_concentration (spherical r) hX ?_ ?_ ?_ ha (by positivity) hu hv s
  · intro i t
    have hh := abs_real_inner_le_norm y.val t.val
    rw [mem_sphere_zero_iff_norm.mp y.property,mem_sphere_zero_iff_norm.mp t.property,
      one_mul] at hh
    unfold X
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hh).trans (hb i t)
  · refine le_trans (Finset.sum_le_sum fun i _ => measureReal_mono ?_) hn
    intro t ht he
    apply ht
    simp [X,he]
  · intro i
    refine (measureReal_mono ?_).trans (abs_cap y hR)
    intro t ht
    rw [Set.mem_ofPred_eq] at ht ⊢
    unfold X at ht
    rw [norm_smul,Real.norm_eq_abs] at ht
    exact le_of_not_gt fun h => ht.not_ge (mul_le_mul h.le (hb i t) (norm_nonneg _) hR)
end CausalEraseGatesRaiseLinearAttentionRecall
