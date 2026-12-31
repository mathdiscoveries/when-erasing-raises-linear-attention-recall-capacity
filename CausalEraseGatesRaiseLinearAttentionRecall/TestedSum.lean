/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.SparseConcentration

/-!
# Centered linear tests of sums with exceptional increments
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
variable {ι α E H : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (μ : Measure α) [IsProbabilityMeasure μ]

/-- Concentration of linear tests around the full mean, even when the
smaller increment bound u has exceptions of mass p. -/
theorem tested_sum (f : E →ₗ[ℝ] H) {Y : α → E} (hi : Integrable Y μ)
    (hm : Measurable fun x => f (Y x)) {B u p a : ℝ}
    (hb : ∀ x, ‖f (Y x)‖ ≤ B) (ht : μ.real {x | u < ‖f (Y x)‖} ≤ p)
    (ha : 0 < a) (hp : 0 ≤ p) (hu : u ≤ a/4)
    (hv : Fintype.card ι * u^2 + Fintype.card ι * (p * B^2) ≤ (a/4)^2) (s : ℝ) :
    (Measure.pi fun _ : ι => μ).real {x |
      a*s ≤ ‖f ((∑ i, Y (x i)) - (Fintype.card ι:ℝ) • (∫ t, Y t ∂μ))‖} ≤
      (exp (1-s) + Fintype.card ι*p) * exp (5/16) := by
  have hn : (∑ _ : ι, μ.real {t | f (Y t) ≠ 0}) ≤ (Fintype.card ι:ℝ) := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_le_of_le_one_right (by positivity) 
      ((measureReal_mono (Set.subset_univ _)).trans_eq (by simp))
  have h := sparse_concentration μ (Y := fun _ : ι => fun t => f (Y t))
    (fun _ => hm) (fun _ => hb) hn (fun _ => ht) ha hp hu hv s
  have he : (∫ t, f (Y t) ∂μ) = f (∫ t, Y t ∂μ) :=
    f.toContinuousLinearMap.integral_comp_comm hi
  simp only [map_sub,map_sum,map_smul]
  simpa only [he,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ] using h
end CausalEraseGatesRaiseLinearAttentionRecall
