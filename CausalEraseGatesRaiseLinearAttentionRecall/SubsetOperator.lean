/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.RankConcentration

/-!
# Operator estimate after deletion of prescribed indices
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator
variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {r d : ℕ} [NeZero r] [NeZero d] {m : ℕ}

/-- Restrict to a deterministic set, such as the complement of deleted blocks,
without changing the underlying product measure. -/
theorem subset_operator {v : α → Direction r} (hv : MeasurePreserving v μ (spherical r))
    {k : α → Direction d} (hk : MeasurePreserving k μ (spherical d))
    (I : Finset (Fin m)) {a : ℝ} (ha : 128 ≤ a)
    (hr : (I.card:ℝ) / r ≤ a^2/48) (hd : (I.card:ℝ) / d ≤ a^2/48)
    (s : ℝ) :
    let X (x : α) := vecMulVec (v x).val (k x).val
    (Measure.pi fun _ : Fin m => μ).real
      {x | a*s ≤ ‖(∑ i ∈ I, X (x i)) - (I.card:ℝ) • (∫ t, X t ∂μ)‖} ≤
      4 * (r + d : ℝ) * exp (-s) := by
  intro X
  let b (i : Fin m) : ℝ := if i ∈ I then 1 else 0
  have he (q : ℕ) : (∑ i, (b i)^2 / q) = (I.card:ℝ)/q := by
    simp [b,ite_pow,ite_div]
    exact (div_eq_mul_inv _ _).symm
  have h := rank_concentration hv hk (w := fun i _ => b i) (fun _ => measurable_const)
    (b := b) (fun i _ => by simp [b,apply_ite abs]) (by linarith : 0 < a)
    (fun i => by unfold b; split <;> linarith)
    ((he r).le.trans hr) ((he d).le.trans hd) s
  have heq (x : Fin m → α) :
      (∑ i, (b i • X (x i) - ∫ t, b i • X t ∂μ)) =
      (∑ i ∈ I, X (x i)) - (I.card:ℝ) • (∫ t, X t ∂μ) := by
    simp only [integral_smul,← smul_sub]
    simp only [b,ite_smul,one_smul,zero_smul,
      ← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_sub_distrib,
      Finset.sum_const,Nat.cast_smul_eq_nsmul]
  simp_rw [← heq]
  exact h
end CausalEraseGatesRaiseLinearAttentionRecall
