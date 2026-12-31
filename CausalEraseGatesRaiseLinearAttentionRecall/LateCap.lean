/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.PrefixCrossing
public import CausalEraseGatesRaiseLinearAttentionRecall.PositiveCap

/-!
# One-sided witnesses for a fresh late key against old keys
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
open scoped InnerProductSpace RealInnerProductSpace Matrix.Norms.Frobenius
variable {r d m N : ℕ} [NeZero r] [NeZero d] {f : Fin m → Fin N}

theorem late_cap (hf : Function.Injective f)
    (j : Fin N) (hj : ∀ i, f i ≠ j) (u : Direction d → Direction d) (hu : Continuous u) :
    (sampleLaw r d N).real {z : Sample r d N | ∃ s : Finset (Fin m), (1-1/20)*(m:ℝ) ≤ s.card ∧
        ∀ i ∈ s, ⟪(u (z j).1).val,(z (f i)).1.val⟫_ℝ < 1/(8*√d)} ≤
      Real.exp (-(m:ℝ)/112) := by
  let _ := spherical_probability r
  let _ := spherical_probability d
  let μ := (spherical d).prod (spherical r)
  have hs : MeasurePreserving (fun x : Sample r d m => fun i => (x i).1)
      (sampleLaw r d m) (Measure.pi fun _ : Fin m => spherical d) :=
    measurePreserving_pi _ _ (fun _ => measurePreserving_fst)
  have hk := hs.comp (subsample_law μ hf)
  have he : MeasurableSet {z : Sample r d N | ∃ s : Finset (Fin m), (1-1/20)*(m:ℝ) ≤ s.card ∧
        ∀ i ∈ s, ⟪(u (z j).1).val,(z (f i)).1.val⟫_ℝ < 1/(8*√d)} := by
    simp only [Set.ofPred_exists,Set.ofPred_and,Set.ofPred_forall]
    apply MeasurableSet.iUnion
    intro s
    refine (measurable_const (a := (1-1/20)*(m:ℝ) ≤ s.card)).setOf.inter ?_
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_lt (by fun_prop) measurable_const
  refine section_bound μ {j} he (by positivity) ?_
  intro z
  simp only [Set.mem_ofPred_eq,Finset.mem_singleton,hj,ite_false,ite_true]
  refine le_trans ?_ (positive_cap m (u (z j).1))
  exact ENNReal.toReal_mono (measure_ne_top _ _) (hk.measure_preimage_le {x : Fin m → Direction d | ∃ s : Finset (Fin m),
    (1-1/20)*(m:ℝ) ≤ s.card ∧ ∀ i ∈ s, ⟪(u (z j).1).val,(x i).val⟫_ℝ < 1/(8*√d)})

theorem both_signs (hf : Function.Injective f) (j : Fin N) (hj : ∀ i, f i ≠ j) :
    (sampleLaw r d N).real {z : Sample r d N |
      ¬ ∀ s : Finset (Fin m), (1-1/20)*(m:ℝ) ≤ s.card →
        (∃ i ∈ s, 1/(8*√d) ≤ ⟪(z j).1.val,(z (f i)).1.val⟫_ℝ) ∧
        (∃ i ∈ s, 1/(8*√d) ≤ -⟪(z j).1.val,(z (f i)).1.val⟫_ℝ)} ≤
      2*Real.exp (-(m:ℝ)/112) := by
  let _ := sampleLaw_probability r d N
  let u : Direction d → Direction d := fun x => ⟨-x.val,mem_sphere_zero_iff_norm.mpr
    ((norm_neg _).trans (mem_sphere_zero_iff_norm.mp x.property))⟩
  rw [two_mul]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add
    (late_cap (r := r) hf j hj id continuous_id) (late_cap hf j hj u (by unfold u; fun_prop))))
  intro z hz
  by_contra h
  apply hz
  intro s hs
  constructor
  · by_contra! hn
    exact h (.inl ⟨s,hs,hn⟩)
  · by_contra! hn
    exact h (.inr ⟨s,hs,by simpa only [u,inner_neg_left] using hn⟩)

end CausalEraseGatesRaiseLinearAttentionRecall
