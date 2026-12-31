/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.ListTails

/-!
# Threshold lists with a length cutoff
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
variable {r m D : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin r)

/-- Select eligible indices whose test vectors pass the energy cutoff
and whose scores reach the threshold. Discard the entire list on overflow.
Negating the test vector implements the own-value test. -/
@[expose] noncomputable def dangerList (D : ℕ) (I : Finset (Fin m)) (w : Fin m → V)
    (C τ : ℝ) (v : Direction r) : Finset (Fin m) :=
  let P := I.filter fun i => ‖w i‖^2 ≤ C ∧ τ ≤ ⟪w i,v.val⟫_ℝ
  if P.card ≤ D then P else ∅

variable {I : Finset (Fin m)} {w : Fin m → EuclideanSpace ℝ (Fin r)} {C τ : ℝ} {v : Direction r}

theorem danger_size : (dangerList D I w C τ v).card ≤ D := by
  unfold dangerList
  dsimp only
  split
  · assumption
  · simp

theorem danger_mem {j : Fin m} (h : j ∈ dangerList D I w C τ v) :
    j ∈ I ∧ ‖w j‖^2 ≤ C ∧ τ ≤ ⟪w j,v.val⟫_ℝ := by
  unfold dangerList at h
  dsimp only at h
  split at h
  · exact Finset.mem_filter.mp h
  · simp at h

theorem danger_complete (h : (I.filter fun i => τ ≤ ⟪w i,v.val⟫_ℝ).card ≤ D)
    (he : ∀ i ∈ I, ‖w i‖^2 ≤ C) :
    dangerList D I w C τ v = I.filter fun i => τ ≤ ⟪w i,v.val⟫_ℝ := by
  have eq : (I.filter fun i => ‖w i‖^2 ≤ C ∧ τ ≤ ⟪w i,v.val⟫_ℝ) =
      I.filter fun i => τ ≤ ⟪w i,v.val⟫_ℝ := by
    ext i
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,he i h.1,h.2⟩⟩
  simp [dangerList,eq,h]

/-- The energy cutoff gives a uniform probability estimate for each
membership event, including on histories with a large test vector. -/
theorem danger_probability [NeZero r] (I : Finset (Fin m)) (w : Fin m → V)
    (D : ℕ) (j : Fin m) {b : ℝ} (ht : 0 < τ) (hb : 0 ≤ b)
    (h : 2*C*b ≤ r*τ^2) :
    (spherical r).real {v | j ∈ dangerList D I w C τ v} ≤ exp (-b) := by
  let _ := spherical_probability r
  by_cases he : ‖w j‖^2 ≤ C
  · refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (deviation_upper (w j) ht ?_)
    · exact fun v hv => (danger_mem hv).2.2
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
      hb).trans h
  have hz (v) : j ∉ dangerList D I w C τ v := fun hv => he (danger_mem hv).2.1
  simpa [hz] using (exp_pos (-b)).le

end CausalEraseGatesRaiseLinearAttentionRecall
