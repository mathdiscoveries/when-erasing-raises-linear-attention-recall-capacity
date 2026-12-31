/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.GateVector
public import CausalEraseGatesRaiseLinearAttentionRecall.PairEstimate

/-!
# Incidence costs in the symmetric erase repair
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix
open scoped InnerProductSpace RealInnerProductSpace
variable {m d D : ℕ} {ι : Type} (B : Finset ι)

/-- Charge the entries sharing one index with the test pair separately. -/
theorem sparse_cost (P : ι → Prop) [DecidablePred P] (hD : (B.filter P).card ≤ D)
    (f : ι → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : ∀ i ∈ B, P i → f i ≤ a) (h₂ : ∀ i ∈ B, ¬ P i → f i ≤ b) :
    ∑ i ∈ B, f i ≤ D*a + B.card*b := by
  calc
    _ ≤ ∑ i ∈ B, ((if P i then a else 0) + b) := by
      refine Finset.sum_le_sum fun i hi => ?_
      split
      · exact (h₁ i hi ‹_›).trans (le_add_of_nonneg_right hb)
      · simpa using h₂ i hi ‹_›
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
        nsmul_eq_mul,nsmul_eq_mul]
      gcongr

theorem sparse_key_cost (B : Finset (Fin m × Fin m)) (k : Fin m → Direction d)
    (i : Fin m) {A : ℝ} (ha : 0 ≤ A)
    (hD : (B.filter fun p => p.1 = i).card ≤ D)
    (hk : ∀ p ∈ B, p.1 ≠ i → |⟪(k p.1).val,(k i).val⟫_ℝ| ≤ A) :
    ∑ p ∈ B, |⟪(k p.1).val,(k i).val⟫_ℝ| ≤ D + B.card*A := by
  have h (p : Fin m × Fin m) (_ : p ∈ B) (_ : p.1 = i) :
      |⟪(k p.1).val,(k i).val⟫_ℝ| ≤ 1 := unit_overlap _ _
  simpa only [mul_one] using sparse_cost B _ hD _ zero_le_one ha h hk

/-- Sum a product with an exceptional first factor, retaining the
aggregate cost of the second factor for all other entries. -/
theorem sparse_mixed_cost (P : ι → Prop) [DecidablePred P] (hD : (B.filter P).card ≤ D)
    (f g : ι → ℝ) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hg : ∑ i ∈ B, |g i| ≤ c)
    (h₁ : ∀ i ∈ B, P i → |f i * g i| ≤ a) (h₂ : ∀ i ∈ B, ¬ P i → |f i| ≤ b) :
    ∑ i ∈ B, |f i * g i| ≤ D*a + b*c := by
  calc
    _ ≤ ∑ i ∈ B, ((if P i then a else 0) + b * |g i|) := by
      refine Finset.sum_le_sum fun i hi => ?_
      split
      · exact (h₁ i hi ‹_›).trans (le_add_of_nonneg_right (by positivity))
      · rw [zero_add,abs_mul]
        exact mul_le_mul_of_nonneg_right (h₂ i hi ‹_›) (abs_nonneg _)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,
        ← Finset.mul_sum]
      gcongr
end CausalEraseGatesRaiseLinearAttentionRecall
