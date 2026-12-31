/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.LateImage

/-!
# Fresh-key scores including the value paired with the query
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
open scoped InnerProductSpace RealInnerProductSpace Matrix.Norms.Frobenius
variable {r d m N : ℕ} [NeZero r] [NeZero d] {f : Fin m → Fin N}
variable {S : Sample r d N → Matrix (Fin r) (Fin d) ℝ} {L A : ℝ}

theorem late_score (i j : Fin N)
    (hS : ∀ i j, Measurable fun z => S z i j)
    (hfix : ∀ z x : Sample r d N, (∀ i, i ≠ j → z i = x i) → S z = S x)
    (ha : 0 < A) (h : 40*L ≤ (d:ℝ)*A^2) :
    (sampleLaw r d N).real {z | A*√(∑ b, ((S z)ᵀ *ᵥ (z i).2.val) b ^ 2) <
      |(z i).2.val ⬝ᵥ (S z *ᵥ (z j).1.val)|} ≤ 2*Real.exp (-(20*L)) := by
  let _ := spherical_probability r
  let _ := spherical_probability d
  obtain ⟨v₀,_⟩ := unit_factor (0 : EuclideanSpace ℝ (Fin r))
  let F (z : Sample r d N) := (S z, if i = j then v₀ else (z i).2)
  let B (p : Matrix (Fin r) (Fin d) ℝ × Direction r) :=
    {x : Direction d × Direction r | let v := if i = j then x.2 else p.2
      A*√(∑ b, (p.1ᵀ *ᵥ v.val) b ^ 2) < |v.val ⬝ᵥ (p.1 *ᵥ x.1.val)|}
  have hF : ∀ z x : Sample r d N, (∀ k, k ≠ j → z k = x k) → F z = F x := by
    intro z x hx
    unfold F
    rw [hfix z x hx]
    by_cases e : i = j
    · simp [e]
    · rw [hx i e]
  have hB (p) : MeasurableSet (B p) := by
    unfold B
    by_cases e : i = j <;> simp only [e,ite_true,ite_false,mulVec,dotProduct,transpose_apply] <;>
      exact measurableSet_lt (by fun_prop) (by fun_prop)
  have eq : {z : Sample r d N | z j ∈ B (F z)} =
      {z | A*√(∑ b, ((S z)ᵀ *ᵥ (z i).2.val) b ^ 2) <
        |(z i).2.val ⬝ᵥ (S z *ᵥ (z j).1.val)|} := by
    by_cases e : i = j <;> simp [B,F,e]
  rw [← eq]
  refine fresh_section ((spherical d).prod (spherical r)) j F hF B hB ?_ (by positivity) ?_
  · rw [eq]
    simp only [mulVec,dotProduct,transpose_apply]
    exact measurableSet_lt (by fun_prop) (by fun_prop)
  intro z
  rw [measureReal_def,Measure.prod_apply_symm (hB _)]
  let p := 2*Real.exp (-(20*L))
  refine (ENNReal.toReal_mono (b := ENNReal.ofReal p) ENNReal.ofReal_ne_top ?_).trans
    (ENNReal.toReal_ofReal (by unfold p; positivity)).le
  apply le_trans (b := ∫⁻ _ : Direction r, ENNReal.ofReal p ∂spherical r)
  · apply lintegral_mono
    intro v
    have hv := ENNReal.ofReal_le_ofReal (fresh_key (S z) (if i = j then v else (F z).2) ha h)
    rw [ofReal_measureReal] at hv
    exact hv
  simp

end CausalEraseGatesRaiseLinearAttentionRecall
