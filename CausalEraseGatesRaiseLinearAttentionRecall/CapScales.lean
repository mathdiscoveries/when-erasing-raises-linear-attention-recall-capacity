/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Moderate

/-!
# Moderate deviations on the old-sample scale for Proposition 4.1
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

theorem scaled_cap {r d m : ℕ → ℕ}
    (hr : Tendsto r atTop atTop)
    (hdm : Tendsto (fun i => (d i:ℝ)/m i) atTop (𝓝 0))
    (hQ : Tendsto (fun i => (r i:ℝ)*d i/m i) atTop atTop)
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∀ u : Direction (r i),
      Real.exp (-((1+δ)*a*((r i:ℝ)*d i/m i)/2)) ≤
        (spherical (r i)).real {w | √(a*d i/m i) ≤ ⟪u.val,w.val⟫_ℝ} := by
  let s i := √(a*d i/m i)
  have hs : Tendsto s atTop (𝓝 0) := by
    simpa [s,mul_div_assoc] using (hdm.const_mul a).sqrt
  have hz : Tendsto (fun i => s i*√(r i:ℝ)) atTop atTop := by
    refine (Real.tendsto_sqrt_atTop.comp (hQ.const_mul_atTop ha)).congr' ?_
    filter_upwards with i
    simp only [Function.comp_apply,s,← Real.sqrt_mul (by positivity : 0 ≤ a*d i/m i)]
    congr 1
    ring
  filter_upwards [cap_moderate hr hs hz hδ] with i hi
  intro u
  refine le_trans (le_of_eq ?_) (hi u)
  unfold s
  rw [Real.sq_sqrt (by positivity)]
  congr 1
  ring

end CausalEraseGatesRaiseLinearAttentionRecall
