/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Displacement
public import CausalEraseGatesRaiseLinearAttentionRecall.EraseNoise

/-!
# Replacing the exact suffix coefficient on each fresh write
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {d r m : ℕ} {e : ℝ}

theorem carried_diagonal (P : Matrix (Fin d) (Fin d) ℝ)
    (x : Direction d) (h : ‖P-1‖ ≤ e) :
    |⟪x.val,(Pᵀ).toEuclideanLin x.val⟫_ℝ - 1| ≤ e := by
  have h₁ : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x.val = x.val := by simp
  have h₂ := abs_real_inner_le_norm x.val (((P-1)ᵀ).toEuclideanLin x.val)
  have h₃ := l2_opNorm_mulVec (P-1)ᵀ x.val
  rw [transpose_norm,mem_sphere_zero_iff_norm.mp x.property,mul_one] at h₃
  rw [mem_sphere_zero_iff_norm.mp x.property,one_mul] at h₂
  have ht := h₂.trans (h₃.trans h)
  rwa [transpose_sub,transpose_one,map_sub,LinearMap.sub_apply,h₁,inner_sub_right,
    real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp x.property,one_pow] at ht

/-- Replace the retained diagonal multiplier in the noise estimate by
one. This single vector estimate is also used for every test value. -/
theorem diagonal_replacement (J : Finset (Fin m)) (i : Fin m) (x : Sample r d m)
    (P : J → Matrix (Fin d) (Fin d) ℝ) (he : 0 ≤ e) (h : ∀ t, ‖P t-1‖ ≤ e) :
    let k := fun t : J => ((P t)ᵀ).toEuclideanLin (x t.val).1.val
    let c := fun t : J => if t.val = i then ⟪(x i).1.val,k t⟫_ℝ else 0
    ‖(∑ t : J, c t • (x t.val).2.val) - (if i ∈ J then (x i).2.val else 0)‖ ≤ e := by
  intro k c
  by_cases hi : i ∈ J
  · let t : J := ⟨i,hi⟩
    rw [Finset.sum_eq_single t,ite_eq_left hi]
    · change ‖(if i = i then ⟪(x i).1.val,k t⟫_ℝ else 0) • (x i).2.val - (x i).2.val‖ ≤ _
      have hs (a : ℝ) : a • (x i).2.val - (x i).2.val = (a-1) • (x i).2.val := by
        rw [sub_smul,one_smul]
      rw [ite_eq_left rfl,hs,norm_smul,mem_sphere_zero_iff_norm.mp (x i).2.property,
        mul_one,Real.norm_eq_abs]
      exact carried_diagonal (P t) (x i).1 (h t)
    · intro u _ hne
      have hu : u.val ≠ i := fun hh => hne (Subtype.ext hh)
      simp [c,hu]
    · simp
  · have hu (u : J) : u.val ≠ i := fun hh => hi (hh ▸ u.property)
    simp [c,hu,hi,he]
end CausalEraseGatesRaiseLinearAttentionRecall
