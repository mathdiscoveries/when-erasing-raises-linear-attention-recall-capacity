/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.MainOperator
public import CausalEraseGatesRaiseLinearAttentionRecall.MainFrobenius
public import CausalEraseGatesRaiseLinearAttentionRecall.RetainedEnergy

/-!
# Uniform energy control for a prescribed deletion
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator
variable {m r d : ℕ} [NeZero r] [NeZero d] {a u s : ℝ}

/-- Control both energy tests for all items outside a fixed retained set. -/
theorem energy_all (I : Finset (Fin m)) (hm : (m:ℝ) ≤ (r:ℝ)*d)
    (ha : 0 < a) (hv : (m:ℝ)*8 ≤ (a/4)^2) (hs : 0 ≤ s) (ht : a*s ≤ m)
    (hu : 128 ≤ u) (hr : (m:ℝ) / r ≤ u^2/48) (hd : (m:ℝ) / d ≤ u^2/48)
    {W : ℝ} (hw : (m:ℝ) + a*s + s * (u*s * √((m:ℝ) + a*s)) ≤ W) :
    (sampleLaw r d m).real {x | ¬ ∀ i, i ∉ I →
      let M := writesOn I x
      (∑ b, (M *ᵥ (x i).1.val) b ^ 2) ≤ W/d ∧
      (∑ b, (Mᵀ *ᵥ (x i).2.val) b ^ 2) ≤ W/r} ≤
    (4 * (r + d : ℝ) * exp (-s) +
      ((m:ℝ)+1) * ((exp (1-s) + m * (2 * (√2 * exp (-(a/16))))) * exp (5/16))) +
      m * (8 * exp (-s/4)) := by
  let _ := sampleLaw_probability r d m
  have hI : (I.card:ℝ) ≤ m := by exact_mod_cast (Finset.card_le_univ I).trans (by simp)
  have ho := main_operator I hu
    ((div_le_div_of_nonneg_right hI (by positivity)).trans hr)
    ((div_le_div_of_nonneg_right hI (by positivity)).trans hd) s
  have hf := main_frobenius I hm ha hv ht
  let P (x : Sample r d m) (i : Fin m) :=
    let M := writesOn I x
    let V := (m:ℝ) + a*s
    let Z := V + s * (u*s * √V)
    i ∉ I → ‖M‖ ≤ u*s → (Mᵀ*M).trace ≤ V →
      (∑ b, (M *ᵥ (x i).1.val) b ^ 2) ≤ Z/d ∧
      (∑ b, (Mᵀ *ᵥ (x i).2.val) b ^ 2) ≤ Z/r
  have he (i) (_ : i ∈ Finset.univ) :
      (sampleLaw r d m).real {x | ¬ P x i} ≤ 8 * exp (-s/4) := by
    by_cases hi : i ∈ I
    · simp [P,hi]; positivity
    simpa only [P,hi,not_false_eq_true,true_implies] using
      retained_energy (r := r) (d := d) I i hi (U := u*s) (V := m + a*s) hs
  have hb := bad_family _ _ P he
  rw [Finset.card_univ,Fintype.card_fin] at hb
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add ho hf)) hb))
  intro x hx
  simp only [Set.mem_union,Set.mem_ofPred_eq]
  by_contra! hn
  apply hx
  intro i hi
  have hf' : ((writesOn I x)ᵀ * writesOn I x).trace ≤ m + a*s := by
    unfold writesOn
    linarith [(abs_lt.mp hn.1.2).2]
  obtain ⟨hk,hv'⟩ := hn.2 i (Finset.mem_univ _) hi hn.1.1.le hf'
  exact ⟨hk.trans (div_le_div_of_nonneg_right hw (by positivity)),
    hv'.trans (div_le_div_of_nonneg_right hw (by positivity))⟩
end CausalEraseGatesRaiseLinearAttentionRecall
