/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.ProjectorTail

/-!
# Raw increments in the product telescope
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.Frobenius
variable {r d : ℕ} [NeZero d] {P A : Matrix (Fin d) (Fin d) ℝ}
    {δ s c β p : ℝ}

omit [NeZero d] in
theorem test_contraction (N : Matrix (Fin r) (Fin d) ℝ) (hP : P = 1 ∨ ‖P‖ ≤ 1) :
    ‖N*P‖ ≤ ‖N‖ := by
  rcases hP with rfl | hp
  · rw [Matrix.mul_one]
  exact (frobenius_norm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hp)

/-- In (3.12) the two image tests can be dependent. Insert a second copy
of the same projector and charge for both exceptional sets. -/
theorem increment_projector (N M : Matrix (Fin r) (Fin d) ℝ) (hn : ‖N‖ ≤ ‖M‖)
    (hA : Aᵀ = A) (ha : ∀ D : Matrix (Fin d) (Fin d) ℝ, ‖D*A‖ ≤ 2*‖D‖)
    (hd : 0 ≤ δ) (hs : s ≤ d*δ^2) (hb : 0 ≤ β)
    (hP : (P = 1 ∧ c = 1) ∨ (‖P‖ ≤ 1 ∧ c = δ))
    (b : Direction d → ℝ) (ht : ∀ k, b k ∈ Set.Icc (0:ℝ) 1)
    (hp : (spherical d).real {k | 2*β < b k} ≤ p) :
    let Y := fun k : Direction d => b k • vecMulVec k.val k.val
    (∀ k, ‖N*Y k*A*P‖ ≤ 2*‖M‖) ∧
    (spherical d).real {k | 2*β*(δ*‖M‖)*(2*c) < ‖N*Y k*A*P‖} ≤
      p + (√2 * exp (-s/4) + √2 * exp (-s/4)) := by
  let _ := spherical_probability d
  intro Y
  let K (k : Direction d) := vecMulVec k.val k.val
  have he (k) : ‖N*Y k*A*P‖ = b k * ‖N*K k*(K k*A*P)‖ := by
    have h : K k * K k = K k := by
      unfold K
      rw [vecMulVec_mul_vecMulVec,unit_dot,one_smul]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc N (K k),h]
    unfold Y K
    rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,norm_smul,Real.norm_of_nonneg (ht k).1]
  have h1 (k) : ‖K k*A*P‖ ≤ 2 := by
    refine (test_contraction _ (hP.imp And.left And.left)).trans ((ha _).trans ?_)
    rw [show ‖K k‖ = 1 from projector_frob k,mul_one]
  constructor
  · intro k
    rw [he,mul_comm 2]
    refine (mul_le_of_le_one_left (norm_nonneg _) (ht k).2).trans
      ((frobenius_norm_mul _ _).trans (mul_le_mul ?_ (h1 k) (norm_nonneg _) (norm_nonneg _)))
    exact (frobenius_norm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (projector_frob k).le).trans hn)
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add hp ((measureReal_union_le _ _).trans (add_le_add (projector_tail N hd hs)
      (suffix_projector hA ha hd hs hP)))))
  intro k hk
  by_contra! h
  simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_lt] at h
  change 2*β*(δ*‖M‖)*(2*c) < ‖N*Y k*A*P‖ at hk
  apply not_le.mpr hk
  rw [he, mul_assoc (2*β)]
  exact mul_le_mul h.1 ((frobenius_norm_mul _ _).trans
    (mul_le_mul (h.2.1.trans (mul_le_mul_of_nonneg_left hn hd)) h.2.2
      (norm_nonneg _) (by positivity))) (norm_nonneg _) (by positivity)
end CausalEraseGatesRaiseLinearAttentionRecall
