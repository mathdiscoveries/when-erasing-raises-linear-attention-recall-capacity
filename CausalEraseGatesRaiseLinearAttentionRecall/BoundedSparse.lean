/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.SparseConcentration

/-!
# Concentration for uniformly bounded sparse summands
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
variable {ι α E : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  (μ : Measure α) [IsProbabilityMeasure μ]

/-- When every increment is bounded, its support probability suffices. -/
theorem bounded_sparse {Y : ι → α → E} (hm : ∀ i, Measurable (Y i))
    {B N a : ℝ} (hb : ∀ i t, ‖Y i t‖ ≤ B)
    (hn : (∑ i, μ.real {t | Y i t ≠ 0}) ≤ N)
    (ha : 0 < a) (hu : B ≤ a/4) (hv : N * B^2 ≤ (a/4)^2) (s : ℝ) :
    (Measure.pi fun _ : ι => μ).real {x | a*s ≤ ‖∑ i, (Y i (x i) - ∫ z, Y i z ∂μ)‖} ≤
      exp (1-s) * exp (5/16) := by
  have ht (i : ι) : μ.real {t | B < ‖Y i t‖} ≤ 0 := by
    simp [fun t => not_lt.mpr (hb i t)]
  simpa only [mul_zero,add_zero] using
    sparse_concentration μ hm hb hn ht ha le_rfl hu (by simpa using hv) s
end CausalEraseGatesRaiseLinearAttentionRecall
