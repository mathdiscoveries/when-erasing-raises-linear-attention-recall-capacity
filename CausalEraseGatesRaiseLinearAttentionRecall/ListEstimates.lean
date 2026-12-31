/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.PairTail

/-!
# Support and coefficient bounds for truncated lists
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
variable {ι α E : Type} [Fintype ι] [MeasurableSpace α] [Zero E]
  {m d D : ℕ}

/-- Use the sum of inclusion probabilities even for overlapping membership events. -/
theorem list_support (μ : Measure α) [IsFiniteMeasure μ] (L : ι → α → Finset (Fin m))
    {Y : ι → α → E} (hz : ∀ i x, L i x = ∅ → Y i x = 0) {N : ℝ}
    (hn : (∑ i, ∑ j, μ.real {x | j ∈ L i x}) ≤ N) :
    (∑ i, μ.real {x | Y i x ≠ 0}) ≤ N := by
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) hn
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le
    Finset.univ (fun j => {x | j ∈ L i x}))
  intro x hx
  obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr (fun h => hx (hz i x h))
  exact Set.mem_iUnion₂.mpr ⟨j,Finset.mem_univ _,hj⟩

/-- The deterministic envelope for the coefficient in the adjoint test. -/
theorem list_norm (k : Fin m → Direction d) (L : Finset (Fin m)) (hL : L.card ≤ D) :
    ‖∑ j ∈ L, (k j).val‖ ≤ (D:ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  simp only [fun j => mem_sphere_zero_iff_norm.mp (k j).property,Finset.sum_const,
    nsmul_eq_mul,mul_one]
  exact_mod_cast hL

/-- The scalar error after removing the distinguished key contribution. -/
theorem list_residual (k : Fin m → Direction d) (z : Direction d)
    (c : Fin m → ℝ) (L : Finset (Fin m)) (hL : L.card ≤ D)
    {A : ℝ} (ha : 0 ≤ A) (hz : ∀ j, |⟪z.val,(k j).val⟫_ℝ - c j| ≤ A) :
    |⟪z.val,∑ j ∈ L, (k j).val⟫_ℝ - ∑ j ∈ L, c j| ≤ D*A := by
  rw [inner_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun j _ => hz j)).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hL) ha
end CausalEraseGatesRaiseLinearAttentionRecall
