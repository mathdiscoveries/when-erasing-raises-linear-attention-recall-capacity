/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Adaptive
public import CausalEraseGatesRaiseLinearAttentionRecall.Measurable
public import CausalEraseGatesRaiseLinearAttentionRecall.EraseGate

/-!
# Erase coefficient deviations simultaneously over the adaptive sample
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
variable {r d m : ℕ} [NeZero r] [NeZero d]

/-- Use zero residual and scale at times without an erase gate. -/
theorem adaptive_erase (D : Fin m → Sample r d m → Matrix (Fin d) (Fin d) ℝ)
    (hD : ∀ i x y, (∀ j, j < i → x j = y j) → D i x = D i y)
    (hm : ∀ t i j, Measurable (fun ω => D t ω i j))
    (ht : ∀ i ω, (D i ω)ᵀ = D i ω) (a β : Fin m → ℝ) {s : ℝ}
    (hs : 8 ≤ s) (ha : ∀ i, 0 ≤ a i) (hf : ∀ i ω, √(((D i ω)ᵀ*D i ω).trace) ≤ 2*a i)
    (hβ : ∀ i, β i = s^2*d*a i) :
    let K := fun i ω => (β i/d) • (1 : Matrix (Fin d) (Fin d) ℝ) + D i ω
    (sampleLaw r d m).real {ω | ∃ i, β i/2 <
      |(d:ℝ)*(d+2)/2*((ω i).1.val ⬝ᵥ (K i ω *ᵥ (ω i).1.val)) - (d:ℝ)/2*(K i ω).trace - β i|}
      ≤ m * (4 * Real.exp (-s/4)) := by
  let _ := spherical_probability r
  let _ := spherical_probability d
  intro K
  let B := fun (i : Fin m) (M : Matrix (Fin d) (Fin d) ℝ) =>
    {x : Direction d | β i/2 <
      |(d:ℝ)*(d+2)/2*(x.val ⬝ᵥ (M *ᵥ x.val)) - (d:ℝ)/2*M.trace - β i|}
  have hB (i M) : MeasurableSet (B i M) := by
    apply measurableSet_lt measurable_const
    apply Continuous.measurable
    simp only [mulVec,dotProduct]
    fun_prop
  refine adaptive_union ((spherical d).prod (spherical r)) K
    (fun i x y h => by simp only [K,hD i x y h])
    (fun i M => Prod.fst ⁻¹' B i M) (fun i M => measurable_fst (hB i M)) ?_ (by positivity) ?_
  · intro i
    have hk (p q) : Measurable (fun ω => K i ω p q) := measurable_const.add (hm i p q)
    have h : Measurable (fun ω : Sample r d m =>
        |(d:ℝ)*(d+2)/2*((ω i).1.val ⬝ᵥ (K i ω *ᵥ (ω i).1.val)) -
          (d:ℝ)/2*(K i ω).trace - β i|) := by
      simp only [← Real.norm_eq_abs]
      refine Measurable.norm ((Measurable.sub (measurable_const.mul ?_)
        (measurable_const.mul ?_)).sub measurable_const)
      · exact Finset.measurable_fun_sum Finset.univ fun p _ =>
          (key_coord i p).mul (Finset.measurable_fun_sum Finset.univ fun q _ =>
            (hk p q).mul (key_coord i q))
      · exact Finset.measurable_fun_sum Finset.univ fun p _ => hk p p
    exact measurableSet_lt measurable_const h
  · intro i z
    rw [measureReal_def,(measurePreserving_fst (μ := spherical d)
      (ν := spherical r)).measure_preimage (hB i (K i z)).nullMeasurableSet]
    exact erase_range (D i z) (ht i z) hs (ha i) (hf i z) (hβ i)

end CausalEraseGatesRaiseLinearAttentionRecall
