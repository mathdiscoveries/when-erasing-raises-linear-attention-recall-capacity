/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.SparseMoment

/-!
# Concentration under sparse support and a separate tail bound
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
variable {ι α E : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  (μ : Measure α) [IsProbabilityMeasure μ]

/-- Common estimate for the scalar, vector and Frobenius tests of Lemma 3.1. -/
theorem sparse_concentration {Y : ι → α → E} (hm : ∀ i, Measurable (Y i))
    {B u N a p : ℝ} (hb : ∀ i t, ‖Y i t‖ ≤ B)
    (hn : (∑ i, μ.real {t | Y i t ≠ 0}) ≤ N)
    (ht : ∀ i, μ.real {t | u < ‖Y i t‖} ≤ p)
    (ha : 0 < a) (hp : 0 ≤ p) (hu : u ≤ a/4)
    (hv : N * u^2 + Fintype.card ι * (p * B^2) ≤ (a/4)^2) (s : ℝ) :
    (Measure.pi fun _ : ι => μ).real {x | a*s ≤ ‖∑ i, (Y i (x i) - ∫ z, Y i z ∂μ)‖} ≤
      (exp (1-s) + Fintype.card ι*p) * exp (5/16) := by
  refine independent_concentration μ hm ?_ ?_ ha hp ?_ ?_ s
  · intro i
    exact Integrable.of_bound (hm i).aestronglyMeasurable B (ae_of_all _ (hb i))
  · intro i
    apply Integrable.of_bound (((hm i).norm.pow_const 2).aestronglyMeasurable) (B^2)
    exact ae_of_all _ fun t => by simpa using pow_le_pow_left₀ (norm_nonneg _) (hb i t) 2
  · have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      (sparse_second_moment μ (hm i) (hb i) (u := u)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right (ht i) (sq_nonneg _))))
    rw [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
    exact h.trans ((add_le_add (mul_le_mul_of_nonneg_right hn (sq_nonneg _)) le_rfl).trans hv)
  · intro i
    exact (measureReal_mono (fun _ h => lt_of_le_of_lt hu h)).trans (ht i)
end CausalEraseGatesRaiseLinearAttentionRecall
