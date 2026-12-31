/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.TraceIntegral
public import CausalEraseGatesRaiseLinearAttentionRecall.Decouple

/-!
# Resampling bound for the trace of one summand against the exponential
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {ι J α : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype J] [DecidableEq J] [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]

theorem trace_decouple {S : (J → α) → Matrix ι ι ℝ} {b : ℝ}
    (hm : Measurable S) (hh : ∀ x, (S x).IsHermitian) (hb : ∀ x, ‖S x‖ ≤ b)
    (i : J) {X : α → Matrix ι ι ℝ} (hx : Measurable X)
    (hs : ∀ t, (X t).IsHermitian) (ht : ∀ t, ‖X t‖ ≤ 1/32)
    (hd : ∀ x u v, S (Function.update x i u) - S (Function.update x i v) = X u - X v) :
    (∫ x, (X (x i) * cfc Real.exp (S x)).trace ∂(Measure.pi fun _ : J => μ)) ≤
      ∫ x, ∫ v, ((X v + (24:ℝ) • (X v)^2) * cfc Real.exp (S x)).trace ∂μ
        ∂(Measure.pi fun _ : J => μ) := by
  let Y (v) := X v + (24:ℝ) • (X v)^2
  have hy : Measurable Y := hx.add ((hx.pow_const 2).const_smul (24:ℝ))
  have hb' (v) : ‖Y v‖ ≤ 1 := compensated_norm (ht v)
  have hu (x : J → α) : Measurable (Function.update x i) :=
    measurable_update'.comp measurable_prodMk_left
  refine decouple μ i (f := fun x => (X (x i) * cfc Real.exp (S x)).trace)
    (g := fun z => (Y z.2 * cfc Real.exp (S z.1)).trace)
    (weight_integrable hm hh hb (hx.comp (measurable_pi_apply i)) (fun x => ht (x i)))
    (weight_integrable (hm.comp measurable_fst) (fun z => hh z.1) (fun z => hb z.1)
      (hy.comp measurable_snd) (fun z => hb' z.2)) ?_ ?_ ?_
  · intro x
    simp only [Function.update_self]
    exact weight_integrable (hm.comp (hu x)) (fun t => hh _) (fun t => hb _) hx ht
  · intro x
    exact weight_integrable (hm.comp ((hu x).comp measurable_fst)) (fun z => hh _)
      (fun z => hb _) (hy.comp measurable_snd) (fun z => hb' z.2)
  · intro x u v
    simp only [Function.update_self]
    conv_rhs => rw [add_comm]
    exact resampled_trace (hh _) (hh _) (hs u) (hs v) (ht u) (ht v) (hd x u v)
end CausalEraseGatesRaiseLinearAttentionRecall
