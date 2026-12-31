/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.EnergyAll
public import CausalEraseGatesRaiseLinearAttentionRecall.CapScore
public import CausalEraseGatesRaiseLinearAttentionRecall.FreshOverlap

/-!
# Changes in readouts and overlaps under deletion
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d m : ℕ}

/-- A perturbation estimate for propagating old column overlaps. -/
theorem inner_movement {p q x y : EuclideanSpace ℝ (Fin r)} {a b c : ℝ}
    (hp : ‖p-x‖ ≤ a) (hq : ‖q-y‖ ≤ a)
    (hx : ‖x‖ ≤ b) (hy : ‖y‖ ≤ b) (hc : |⟪x,y⟫_ℝ| ≤ c) :
    |⟪p,q⟫_ℝ| ≤ c + (a*(b+a)+b*a) := by
  have ha := (norm_nonneg _).trans hp
  have hb := (norm_nonneg _).trans hx
  have hq' : ‖q‖ ≤ b+a := by
    simpa using (norm_add_le y (q-y)).trans (add_le_add hy hq)
  have he : ⟪p,q⟫_ℝ = ⟪x,y⟫_ℝ + (⟪p-x,q⟫_ℝ + ⟪x,q-y⟫_ℝ) := by
    rw [inner_sub_left,inner_sub_right]; ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add hc ((abs_add_le _ _).trans (add_le_add
    ((abs_real_inner_le_norm _ _).trans ?_) ((abs_real_inner_le_norm _ _).trans ?_))))
  · gcongr
  gcongr

theorem image_motion {S M : Matrix (Fin r) (Fin d) ℝ} {a : ℝ} (h : ‖S-M‖ ≤ a)
    (k : Direction d) :
    ‖S.toEuclideanLin k.val - M.toEuclideanLin k.val‖ ≤ a := by
  have ht := l2_opNorm_mulVec (S-M) k.val
  rw [mem_sphere_zero_iff_norm.mp k.property,mul_one] at ht
  rw [← LinearMap.sub_apply,← map_sub]
  exact ht.trans h

theorem deletion_motion (I : Finset (Fin m)) (i : Fin m) (x : Sample r d m) :
    ‖writesOn I x - writesOn (I.erase i) x‖ ≤ 1 := by
  by_cases hi : i ∈ I
  · rw [writes_split hi,add_sub_cancel_right]
    exact rank_norm _ _
  rw [Finset.erase_eq_of_notMem hi,sub_self,norm_zero]; norm_num

theorem two_deletions (I : Finset (Fin m)) (i j : Fin m) (x : Sample r d m) :
    ‖writesOn I x - writesOn ((I.erase i).erase j) x‖ ≤ 2 :=
  (norm_sub_le_norm_sub_add_norm_sub _ (writesOn (I.erase i) x) _).trans
    ((add_le_add (deletion_motion I i x) (deletion_motion (I.erase i) j x)).trans (by norm_num))

/-- Restore the two omitted writes, also allowing a repeated index. -/
theorem restored_images (S M : Matrix (Fin r) (Fin d) ℝ)
    (i j : Direction d) (v : Direction r) {W H A : ℝ}
    (h : ‖S-M‖ ≤ 2) (hM : ‖M‖ ≤ H) (ha : 0 ≤ A)
    (hi : (∑ b, (M *ᵥ i.val) b ^ 2) ≤ W/d)
    (hj : (∑ b, (M *ᵥ j.val) b ^ 2) ≤ W/d)
    (hv : (∑ b, (Mᵀ *ᵥ v.val) b ^ 2) ≤ W/r) :
    ‖S.toEuclideanLin i.val‖ ≤ √(W/d)+2 ∧
    ‖(Sᵀ).toEuclideanLin v.val‖ ≤ √(W/r)+2 ∧
    (|(M *ᵥ i.val) ⬝ᵥ (M *ᵥ j.val)| ≤ A * (‖M‖ * √(∑ b, (M *ᵥ i.val) b ^ 2)) →
    |⟪S.toEuclideanLin i.val,S.toEuclideanLin j.val⟫_ℝ| ≤
      A*(H*√(W/d)) + (2*(√(W/d)+2)+√(W/d)*2)) := by
  have ht : ‖Sᵀ-Mᵀ‖ ≤ 2 := by rw [← transpose_sub,transpose_norm]; exact h
  have h₁ := Real.sqrt_le_sqrt hi
  have h₂ := Real.sqrt_le_sqrt hj
  have h₃ := Real.sqrt_le_sqrt hv
  rw [readout_energy,Real.sqrt_sq (norm_nonneg _)] at h₁ h₂ h₃
  refine ⟨?_,?_,fun hc => inner_movement (image_motion h i) (image_motion h j) h₁ h₂ ?_⟩
  · simpa using (norm_add_le _ _).trans (add_le_add h₁ (image_motion h i))
  · simpa using (norm_add_le _ _).trans (add_le_add h₃ (image_motion ht v))
  rw [← dot_real_inner]
  exact hc.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hM (sqrt_le_sqrt hi) (sqrt_nonneg _) ((norm_nonneg _).trans hM)) ha)
end CausalEraseGatesRaiseLinearAttentionRecall
