/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.OmittedBound

/-!
# Diagonal and vector contributions of omitted writes
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
variable {r d m : ℕ} [NeZero r] [NeZero d] {A L a s : ℝ}

omit [NeZero r] [NeZero d] in
theorem add_unit_energy {q : ℕ} (u : Direction q) (x : Fin q → ℝ) {V : ℝ}
    (h : (∑ b, x b ^ 2) ≤ V) :
    (∑ b, (u.val.ofLp + x) b ^ 2) ≤ 2 + 2*V := by
  have hu : (∑ b, u.val b ^ 2) = 1 := by simpa [dotProduct,sq] using unit_dot u
  calc
    _ ≤ ∑ b, (2 * u.val b ^ 2 + 2 * x b ^ 2) := by
      apply Finset.sum_le_sum
      intro b _
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (u.val b - x b)]
    _ ≤ _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hu]; linarith

/-- The vector bounds and the diagonal estimate of H3 for one omitted item. -/
theorem omitted_diagonal {I : Finset (Fin m)} {i : Fin m} (hi : i ∈ I)
    (hA : 0 < A) (h : 40*L ≤ (d:ℝ)*A^2) (hm : (m:ℝ) ≤ (r:ℝ)*d)
    (ha : 0 < a) (hv : (m:ℝ)*8 ≤ (a/4)^2) (hs : 0 ≤ s) (ht : a*s ≤ m)
    {N : ℝ} (hn : (I.card:ℝ) ≤ N) :
    (sampleLaw r d m).real {x |
      let B := writesOn I x
      let V := s * (N + a*s)
      ¬ ((∑ b, (B *ᵥ (x i).1.val) b ^ 2) ≤ 2 + 2 * (V / d) ∧
        (∑ b, (Bᵀ *ᵥ (x i).2.val) b ^ 2) ≤ 2 + 2 * (V / r) ∧
        |(x i).2.val ⬝ᵥ (B *ᵥ (x i).1.val) - 1| ≤ A * √(V / r))} ≤
      ((m:ℝ)+1) * ((exp (1-s) + m * (2 * (√2 * exp (-(a/16))))) * exp (5/16)) +
      (2 * (√2 * exp (-s/4)) + 2 * exp (-(20*L))) := by
  let _ := sampleLaw_probability r d m
  have hn' : ((I.erase i).card:ℝ) ≤ N := le_trans (by exact_mod_cast (Finset.card_erase_le (s := I) (a := i))) hn
  refine (measureReal_mono ?_).trans (omitted_bound (Finset.notMem_erase i I)
    (Finset.notMem_erase i I) hA h hm ha hv hs ht hn')
  intro x hx h
  obtain ⟨hk,hv',hz⟩ := h
  apply hx
  dsimp only
  rw [writes_diagonal hi,add_sub_cancel_left,(writes_self hi x).1,(writes_self hi x).2]
  exact ⟨add_unit_energy _ _ hk,add_unit_energy _ _ hv',hz⟩
end CausalEraseGatesRaiseLinearAttentionRecall
