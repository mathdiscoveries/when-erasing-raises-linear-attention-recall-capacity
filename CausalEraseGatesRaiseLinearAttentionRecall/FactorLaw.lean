/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Probability.Independence.Conditional

/-!
# Passing to independent driving keys in the conditional product estimate
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory ProbabilityTheory MeasurableSpace
variable {Ω U V K : Type} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace K]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {hm : m ≤ mΩ}
  [CountableOrCountablyGenerated Ω (U × V)]
  {u : Ω → U} {v : Ω → V}

/-- In (3.12) take u to be all test data, v the family of factors and F the gate
construction on fresh keys. No independence from the original keys is needed. -/
theorem factor_resampling (hu : Measurable u) (hv : Measurable v)
    (hind : CondIndepFun m hm u v μ)
    (ν : Measure K) [IsProbabilityMeasure ν] (F : Ω → K → V)
    (hF : ∀ ω, Measurable (F ω))
    (hlaw : ∀ᵐ ω ∂μ.trim hm, (condExpKernel μ m ω).map v = ν.map (F ω)) :
    ∀ᵐ ω ∂μ.trim hm, (condExpKernel μ m ω).map (fun x => (u x,v x)) =
      (((condExpKernel μ m ω).map u).prod ν).map (fun z => (z.1, F ω z.2)) := by
  have hi := (condIndepFun_iff_map_prod_eq_prod_map_map hu hv).mp hind
  filter_upwards [hi,hlaw] with ω hi hw
  rw [Kernel.map_apply _ (hu.prodMk hv), Kernel.prod_apply, Kernel.map_apply _ hu,
    Kernel.map_apply _ hv, hw] at hi
  rw [hi]
  have h := Measure.map_prod_map ((condExpKernel μ m ω).map u) ν
    measurable_id (hF ω)
  rw [Measure.map_id] at h
  exact h

/-- Transfer a bound valid for each fixed test object under a fresh sample law. -/
theorem fresh_factor_bound (ξ : Measure U) [IsProbabilityMeasure ξ]
    (ν : Measure K) [IsProbabilityMeasure ν] {F : K → V} (hF : Measurable F)
    {E : Set (U × V)} (hE : MeasurableSet E) {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ a, ν.real {x | (a, F x) ∈ E} ≤ p) :
    ((ξ.prod ν).map (fun z => (z.1, F z.2))).real E ≤ p := by
  have hf : Measurable (fun z : U × K => (z.1, F z.2)) := measurable_fst.prodMk (hF.comp measurable_snd)
  rw [measureReal_def, Measure.map_apply hf hE, Measure.prod_apply (hf hE)]
  refine (ENNReal.toReal_mono (b := ENNReal.ofReal p) ENNReal.ofReal_ne_top ?_).trans
    (ENNReal.toReal_ofReal hp).le
  apply le_trans (b := ∫⁻ _ : U, ENNReal.ofReal p ∂ξ)
  · apply lintegral_mono
    intro a
    have ha := ENNReal.ofReal_le_ofReal (h a)
    rw [ofReal_measureReal] at ha
    exact ha
  simp

end CausalEraseGatesRaiseLinearAttentionRecall
