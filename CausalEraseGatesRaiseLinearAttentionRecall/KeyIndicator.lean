/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.ListCorrection

/-!
# Distinguished key and pole in the repair batch
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {r d m D : ℕ} (k : Fin m → Direction d)
  (L : ι → Direction r → Finset (Fin m))

omit [Fintype ι] [DecidableEq ι] in
theorem indicator_key (p : Fin m) {A : ℝ} (ha : 0 ≤ A)
    (hk : ∀ j, p ≠ j → |⟪(k p).val,(k j).val⟫_ℝ| ≤ A) (j : Fin m) :
    |⟪(k p).val,(k j).val⟫_ℝ - (if j = p then 1 else 0)| ≤ A := by
  by_cases h : j = p
  · subst j
    simpa [mem_sphere_zero_iff_norm.mp (k p).property] using ha
  simpa [h] using hk j (Ne.symm h)

omit [DecidableEq ι] in
theorem indicator_budget (p : Fin m) :
    (∑ i, ∑ j, (spherical r).real {t | j ∈ L i t} * (if j = p then 1 else 0)) =
      ∑ i, (spherical r).real {t | p ∈ L i t} := by simp

omit [DecidableEq ι] in
theorem indicator_count (x : ι → Direction r) (p : Fin m) :
    (∑ i, ∑ j ∈ L i (x i), if j = p then (1:ℝ) else 0) =
      ((Finset.univ.filter fun i => p ∈ L i (x i)).card:ℝ) := by
  simp only [Finset.sum_ite_eq']
  simp

omit [DecidableEq ι] in
/-- Replacing each inner product by a reference value `b i` within `R` of it
costs at most `R` per list containing `p`, hence at most `D * R` in total. -/
theorem indicator_error (x : ι → Direction r) (p : Fin m) (y : Direction r)
    (b : ι → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hb : ∀ i, |⟪y.val,(x i).val⟫_ℝ - b i| ≤ R)
    (hd : (Finset.univ.filter fun i => p ∈ L i (x i)).card ≤ D) :
    |(∑ i, ⟪y.val,(x i).val⟫_ℝ * (∑ j ∈ L i (x i), if j = p then (1:ℝ) else 0)) -
      (∑ i, b i * (if p ∈ L i (x i) then 1 else 0))| ≤ D * R := by
  simp only [Finset.sum_ite_eq', ← Finset.sum_sub_distrib, ← sub_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, R * (if p ∈ L i (x i) then 1 else 0) := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases h : p ∈ L i (x i) <;> simp [h,hb]
    _ ≤ _ := by
      simpa [← Finset.mul_sum,← Finset.sum_filter,mul_comm] using
        mul_le_mul_of_nonneg_right (show ((Finset.univ.filter fun i => p ∈ L i (x i)).card:ℝ) ≤
          D by exact_mod_cast hd) hR
end CausalEraseGatesRaiseLinearAttentionRecall
