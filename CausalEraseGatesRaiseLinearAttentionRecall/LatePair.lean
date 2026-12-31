/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.LateScore
public import CausalEraseGatesRaiseLinearAttentionRecall.PairTail

/-!
# Uniform exceptions for the late key and a single comparison item
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
open scoped InnerProductSpace RealInnerProductSpace Matrix.Norms.Frobenius
variable {r d m N : ℕ} [NeZero r] [NeZero d] {f : Fin m → Fin N}
variable {S : Sample r d N → Matrix (Fin r) (Fin d) ℝ} {L A : ℝ}

variable {R : ℝ}

theorem bad_family {Ω ι : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (s : Finset ι) (P : Ω → ι → Prop) {a : ℝ}
    (h : ∀ i ∈ s, μ.real {z | ¬ P z i} ≤ a) :
    μ.real {z | ¬ ∀ i ∈ s, P z i} ≤ s.card*a := by
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) ((measureReal_biUnion_finset_le (μ := μ)
    s (fun i => {z | ¬ P z i})).trans ?_)
  · intro z hz
    simp only [Set.mem_ofPred_eq,not_forall] at hz
    obtain ⟨i,hi,he⟩ := hz
    exact Set.mem_iUnion₂.mpr ⟨i,hi,he⟩
  simpa using Finset.sum_le_sum h

theorem late_pair (i j : Fin N)
    (hS : ∀ i j, Measurable fun z => S z i j)
    (hfix : ∀ z x : Sample r d N, (∀ i, i ≠ j → z i = x i) → S z = S x)
    (hL : 0 ≤ L) (ha : 0 < A) (hr : 0 ≤ R)
    (had : 40*L ≤ (d:ℝ)*A^2) (hrr : 40*L ≤ (r:ℝ)*R^2) :
    (sampleLaw r d N).real {z | ¬ (
        (i ≠ j → |⟪(z j).1.val,(z i).1.val⟫_ℝ| ≤ A ∧ |⟪(z i).2.val,(z j).2.val⟫_ℝ| ≤ R) ∧
        |(z i).2.val ⬝ᵥ (S z *ᵥ (z j).1.val)| ≤ A*√(∑ b, ((S z)ᵀ *ᵥ (z i).2.val) b ^ 2))} ≤
      6*Real.exp (-(10*L)) := by
  let _ := spherical_probability r
  let _ := spherical_probability d
  let _ := sampleLaw_probability r d N
  have h₁ : (sampleLaw r d N).real {z |
      ¬ (i ≠ j → |⟪(z j).1.val,(z i).1.val⟫_ℝ| ≤ A ∧ |⟪(z i).2.val,(z j).2.val⟫_ℝ| ≤ R)} ≤
      4*Real.exp (-(10*L)) := by
    by_cases hij : i = j
    · simp [hij]; positivity
    have h₂ := pair_cap (r := r) (d := d) Prod.fst measurePreserving_fst (Ne.symm hij) ha.le
    have h₃ := pair_cap (r := r) (d := d) Prod.snd measurePreserving_snd hij hr
    refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
      ((add_le_add h₂ h₃).trans ?_))
    · intro z hz
      by_contra hn
      apply hz
      intro _
      exact ⟨le_of_not_gt fun h => hn (.inl h.le),le_of_not_gt fun h => hn (.inr h.le)⟩
    linarith [Real.exp_le_exp.mpr (show -(d:ℝ)*A^2/2 ≤ -(10*L) by linarith),
      Real.exp_le_exp.mpr (show -(r:ℝ)*R^2/2 ≤ -(10*L) by linarith)]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    ((add_le_add h₁ (late_score i j hS hfix ha had)).trans ?_))
  · intro z hz
    by_contra hn
    exact hz ⟨of_not_not fun hh => hn (.inl hh),le_of_not_gt fun hh => hn (.inr hh)⟩
  linarith [Real.exp_le_exp.mpr (show -(20*L) ≤ -(10*L) by linarith)]

end CausalEraseGatesRaiseLinearAttentionRecall
