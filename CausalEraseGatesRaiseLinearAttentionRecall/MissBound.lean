/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.MissEvent
public import CausalEraseGatesRaiseLinearAttentionRecall.Subsample

/-!
# Transfer from independent trials to a matrix determined outside the window
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
open scoped InnerProductSpace RealInnerProductSpace Matrix.Norms.Frobenius
variable {r d m N : ℕ} {ϑ γ : ℝ} {f : Fin m → Fin N}
    {J : Finset (Fin N)} {S : Sample r d N → Matrix (Fin r) (Fin d) ℝ}

theorem miss_bound [NeZero r] [NeZero d] {P : ℝ} (A : Set (Sample r d m))
    (hf : Function.Injective f) (hj : ∀ i, f i ∉ J)
    (hS : ∀ i j, Measurable fun z => S z i j)
    (hst : ∀ z x : Sample r d N, S (fun i => if i ∈ J then x i else z i) = S z)
    (h : ∀ z ∉ A, ∀ T : Matrix (Fin r) (Fin d) ℝ, 0 < ‖T‖ →
      (sampleLaw r d N).real {w | ¬ ∃ i : Fin m,
        |(z i).2.val ⬝ᵥ (T *ᵥ (z i).1.val)| ≤ 2/√ϑ*‖T‖/√m ∧
        (r:ℝ)*(∑ b, (Tᵀ *ᵥ (z i).2.val) b ^ 2) ≤ 2*‖T‖^2/ϑ ∧
        ∃ j ∈ J, 0 ≤ ⟪(z i).1.val,(w j).1.val⟫_ℝ ∧
          (z i).2.val ⬝ᵥ (T *ᵥ (z i).1.val) + γ*√(log ((r:ℝ)*d)/((r:ℝ)*d))*‖T‖ ≤
            (w j).2.val ⬝ᵥ (T *ᵥ (z i).1.val)} ≤ Real.exp (-(J.card:ℝ)*P)) :
    (sampleLaw r d N).real {z : Sample r d N | 0 < ‖S z‖ ∧ ¬ ∃ i : Fin m,
      |(z (f i)).2.val ⬝ᵥ (S z *ᵥ (z (f i)).1.val)| ≤ 2/√ϑ*‖S z‖/√m ∧
      (r:ℝ)*(∑ b, ((S z)ᵀ *ᵥ (z (f i)).2.val) b ^ 2) ≤ 2*‖S z‖^2/ϑ ∧
      ∃ j ∈ J, 0 ≤ ⟪(z (f i)).1.val,(z j).1.val⟫_ℝ ∧
        (z (f i)).2.val ⬝ᵥ (S z *ᵥ (z (f i)).1.val) + γ*√(log ((r:ℝ)*d)/((r:ℝ)*d))*‖S z‖ ≤
          (z j).2.val ⬝ᵥ (S z *ᵥ (z (f i)).1.val)} ≤
      (sampleLaw r d m).real A + Real.exp (-(J.card:ℝ)*P) := by
  let _ := spherical_probability d
  let _ := spherical_probability r
  refine exceptional_section ((spherical d).prod (spherical r)) J hf hj A
    (miss_measurable f J ϑ γ hS) (by positivity) ?_
  intro z hz
  by_cases h0 : 0 < ‖S z‖
  · refine le_trans (measureReal_mono ?_) (h _ hz _ h0)
    intro x hx
    simp only [Set.mem_ofPred_eq, hst, hj, ite_false, Function.comp_apply] at hx ⊢
    rintro ⟨i, hi, hi', j, hj', hk, hv⟩
    exact hx.2 ⟨i, hi, hi', j, hj', by rw [ite_eq_left hj']; exact hk, by rw [ite_eq_left hj']; exact hv⟩
  · simp only [Set.mem_ofPred_eq, hst, h0, false_and, Set.ofPred_false, measureReal_empty]
    positivity

end CausalEraseGatesRaiseLinearAttentionRecall
