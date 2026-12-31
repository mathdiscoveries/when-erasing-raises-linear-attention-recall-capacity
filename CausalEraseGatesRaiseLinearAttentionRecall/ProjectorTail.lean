/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.SparseFrobenius
public import CausalEraseGatesRaiseLinearAttentionRecall.NormBounds
public import CausalEraseGatesRaiseLinearAttentionRecall.Bilinear

/-!
# Two image tests for a spherical projector in the erase product
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.Frobenius
variable {r d : ℕ}

theorem projector_frob (k : Direction d) : ‖vecMulVec k.val k.val‖ = 1 := by
  rw [frobenius_trace,sparse_rank_norm k k.val,mem_sphere_zero_iff_norm.mp k.property]

theorem projector_test (M : Matrix (Fin r) (Fin d) ℝ) (k : Direction d) :
    ‖M * vecMulVec k.val k.val‖ = ‖M.toEuclideanLin k.val‖ := by
  rw [mul_vecMulVec,← frobenius_norm_transpose,transpose_vecMulVec,frobenius_trace]
  exact sparse_rank_norm k (M.toEuclideanLin k.val)

/-- Reuse the image tail for both sides of the rank-one product increment. -/
theorem projector_tail [NeZero d] (M : Matrix (Fin r) (Fin d) ℝ) {δ s : ℝ}
    (hd : 0 ≤ δ) (hs : s ≤ d*δ^2) :
    (spherical d).real {k : Direction d | δ*‖M‖ < ‖M * vecMulVec k.val k.val‖} ≤
      √2 * exp (-s/4) := by
  let _ := spherical_probability d
  refine (measureReal_mono ?_).trans (image_tail M s)
  intro k hk
  change δ*‖M‖ < ‖M * vecMulVec k.val k.val‖ at hk
  rw [projector_test] at hk
  have h := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hk (by positivity) (by decide : 2 ≠ 0))
    (show 0 < (d:ℝ) by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d))
  have hp : 0 ≤ (Mᵀ*M).trace := by
    simp only [trace,diag_apply,mul_apply,transpose_apply]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [mul_pow,frobenius_trace,Real.sq_sqrt hp,← real_inner_self_eq_norm_sq,← dot_real_inner,
    ← mul_assoc] at h
  exact (mul_le_mul_of_nonneg_right hs hp).trans_lt h

/-- For a single image test the suffix is also tested against a fresh key.
For the full matrix test its deterministic norm bound suffices. -/
theorem suffix_projector [NeZero d] {A P : Matrix (Fin d) (Fin d) ℝ}
    (hA : Aᵀ = A) (ha : ∀ N : Matrix (Fin d) (Fin d) ℝ, ‖N*A‖ ≤ 2*‖N‖)
    {δ s c : ℝ} (hd : 0 ≤ δ) (hs : s ≤ d*δ^2)
    (hP : (P = 1 ∧ c = 1) ∨ (‖P‖ ≤ 1 ∧ c = δ)) :
    (spherical d).real {k : Direction d | 2*c < ‖vecMulVec k.val k.val*A*P‖} ≤
      √2 * exp (-s/4) := by
  let _ := spherical_probability d
  rcases hP with ⟨rfl,rfl⟩ | ⟨hp,hc⟩
  · have h (k : Direction d) : ‖vecMulVec k.val k.val*A*1‖ ≤ 2*1 := by
      rw [Matrix.mul_one]
      exact (ha _).trans_eq (by rw [projector_frob])
    simp only [not_lt.mpr (h _),Set.ofPred_false,measureReal_empty]
    positivity
  rw [hc]
  refine (measureReal_mono ?_).trans (projector_tail (Pᵀ*A) hd hs)
  intro k hk
  change 2*δ < ‖vecMulVec k.val k.val*A*P‖ at hk
  rw [← frobenius_norm_transpose,transpose_mul,transpose_mul,transpose_vecMulVec,hA,
    ← Matrix.mul_assoc] at hk
  have hh := ha Pᵀ
  rw [frobenius_norm_transpose] at hh
  rw [mul_comm 2] at hk
  exact (mul_le_mul_of_nonneg_left (by linarith : ‖Pᵀ*A‖ ≤ 2) hd).trans_lt hk
end CausalEraseGatesRaiseLinearAttentionRecall
