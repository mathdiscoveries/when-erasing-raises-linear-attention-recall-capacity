/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.SparseProjection

/-!
# Resampling a pole chosen from the same set of spherical values
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
variable {ι α E : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- A pole chosen from the same sample can be frozen by replacing its
coordinate at the cost of two deterministic summand bounds. -/
theorem sampled_pole (μ : Measure α) [IsProbabilityMeasure μ] (l : ι)
    (X : α → ι → α → E) (M : α → ι → E)
    (hm : ∀ i, Measurable (fun x : ι → α => X (x l) i (x i) - M (x l) i))
    {B a p : ℝ} (hb : ∀ y i t, ‖X y i t‖ ≤ B) (hp : 0 ≤ p)
    (hf : ∀ y, (Measure.pi fun _ : ι => μ).real
      {x | a ≤ ‖∑ i, (X y i (x i) - M y i)‖} ≤ p) :
    (Measure.pi fun _ : ι => μ).real
      {x | a + 2*B ≤ ‖∑ i, (X (x l) i (x i) - M (x l) i)‖} ≤ p := by
  refine section_bound μ {l}
    (measurableSet_le measurable_const (Finset.measurable_fun_sum _ (fun i _ => hm i)).norm)
    hp (fun z => (measureReal_mono ?_).trans (hf (z l)))
  intro x hx
  simp only [Set.mem_ofPred_eq,Finset.mem_singleton,ite_true] at hx ⊢
  let Y (i : ι) (t : α) := X (z l) i t - M (z l) i
  have hdiff :
      (∑ i, Y i (if i = l then z i else x i)) - (∑ i, Y i (x i)) =
        X (z l) l (z l) - X (z l) l (x l) := by
    rw [← Finset.sum_sub_distrib,Finset.sum_eq_single l]
    · simp [Y]
    · intro i _ hi
      simp [hi]
    · simp
  have he := norm_sub_norm_le (∑ i, Y i (if i = l then z i else x i)) (∑ i, Y i (x i))
  rw [hdiff] at he
  have hh := he.trans ((norm_sub_le _ _).trans (add_le_add (hb _ _ _) (hb _ _ _)))
  change a + 2*B ≤ ‖∑ i, Y i (if i = l then z i else x i)‖ at hx
  change a ≤ ‖∑ i, Y i (x i)‖
  linarith
end CausalEraseGatesRaiseLinearAttentionRecall
