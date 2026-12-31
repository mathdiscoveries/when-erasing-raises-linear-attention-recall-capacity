/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.LatePair
public import CausalEraseGatesRaiseLinearAttentionRecall.Discard

/-!
# Simultaneous initial estimates on the terminal window
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
open scoped InnerProductSpace RealInnerProductSpace Matrix.Norms.Frobenius
variable {r d m N : ℕ} [NeZero r] [NeZero d] {f : Fin m → Fin N}
variable {S : Sample r d N → Matrix (Fin r) (Fin d) ℝ} {L A : ℝ}

variable {R : ℝ}

theorem late_regular (I J : Finset (Fin N)) (hf : Function.Injective f)
    (hj : ∀ i, f i ∉ J) (hm : 1120*L ≤ (m:ℝ))
    (hS : ∀ i j, Measurable fun z => S z i j)
    (hfixed : ∀ j ∈ J, ∀ z x : Sample r d N, (∀ i, i ≠ j → z i = x i) → S z = S x)
    (hL : 0 ≤ L) (ha : 0 < A) (hr : 0 ≤ R)
    (had : 40*L ≤ (d:ℝ)*A^2) (hrr : 40*L ≤ (r:ℝ)*R^2) :
    (sampleLaw r d N).real {z | ¬ ∀ j ∈ J,
      ((r:ℝ)*(∑ b, ((S z)ᵀ *ᵥ (z j).2.val) b ^ 2) ≤ 50*L*‖S z‖^2) ∧
      (
      ∀ s : Finset (Fin m), (1-1/20)*(m:ℝ) ≤ s.card →
        (∃ i ∈ s, 1/(8*√d) ≤ ⟪(z j).1.val,(z (f i)).1.val⟫_ℝ) ∧
        (∃ i ∈ s, 1/(8*√d) ≤ -⟪(z j).1.val,(z (f i)).1.val⟫_ℝ)) ∧
      ∀ i ∈ I,
        (i ≠ j → |⟪(z j).1.val,(z i).1.val⟫_ℝ| ≤ A ∧ |⟪(z i).2.val,(z j).2.val⟫_ℝ| ≤ R) ∧
        |(z i).2.val ⬝ᵥ (S z *ᵥ (z j).1.val)| ≤ A*√(∑ b, ((S z)ᵀ *ᵥ (z i).2.val) b ^ 2)} ≤
      J.card*((4+I.card*6)*Real.exp (-(10*L))) := by
  let _ := sampleLaw_probability r d N
  apply bad_family
  intro j hj'
  have hfix := hfixed j hj'
  have hp := bad_family (sampleLaw r d N) I (fun z i =>
        (i ≠ j → |⟪(z j).1.val,(z i).1.val⟫_ℝ| ≤ A ∧ |⟪(z i).2.val,(z j).2.val⟫_ℝ| ≤ R) ∧
        |(z i).2.val ⬝ᵥ (S z *ᵥ (z j).1.val)| ≤ A*√(∑ b, ((S z)ᵀ *ᵥ (z i).2.val) b ^ 2)) (fun i _ => late_pair i j hS hfix hL ha hr had hrr)
  have he := late_image L j hS hfix
  have hs := both_signs (r := r) (d := d) hf j (fun i e => hj i (e.symm ▸ hj'))
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    ((add_le_add he ((measureReal_union_le _ _).trans (add_le_add hs hp))).trans ?_))
  · intro z hz
    by_contra hn
    exact hz ⟨le_of_not_gt fun h => hn (.inl h),
      of_not_not fun h => hn (.inr (.inl h)),of_not_not fun h => hn (.inr (.inr h))⟩
  have h₁ := Real.exp_le_exp.mpr (show -(50*L)/4 ≤ -(10*L) by linarith)
  have h₂ := Real.exp_le_exp.mpr (show -(m:ℝ)/112 ≤ -(10*L) by linarith)
  linarith [mul_le_mul_of_nonneg_right (show √2 ≤ 2 by norm_num [Real.sqrt_le_iff])
    (Real.exp_pos (-(50*L)/4)).le]

end CausalEraseGatesRaiseLinearAttentionRecall
