/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.JointLaw
public import CausalEraseGatesRaiseLinearAttentionRecall.Resample

/-!
# Conditioning on all data except selected keys
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
variable {r d m : ℕ} [NeZero r] [NeZero d]

/-- Freeze the values and all keys except the ones driving the product.
The independent copy has the full index set, allowing arbitrary ordered sublists. -/
theorem key_section (J : Finset (Fin m)) {E : Set (Sample r d m)}
    (hE : MeasurableSet E) {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ z : Sample r d m, (Measure.pi fun _ : Fin m => spherical d).real
      {x | (fun i => (if i ∈ J then x i else (z i).1, (z i).2)) ∈ E} ≤ p) :
    (sampleLaw r d m).real E ≤ p := by
  let _ := spherical_probability r
  let _ := spherical_probability d
  let μ := Measure.pi fun _ : Fin m => spherical d
  let ν := Measure.pi fun _ : Fin m => spherical r
  let F (z : (Fin m → Direction d) × (Fin m → Direction r)) : Sample r d m :=
    fun i => (z.1 i,z.2 i)
  have hf : Measurable F := by unfold F; fun_prop
  have he := measurePreserving_arrowProdEquivProdArrow (Direction d) (Direction r)
    (Fin m) (fun _ => spherical d) (fun _ => spherical r)
  have heq : (μ.prod ν).real (F ⁻¹' E) = (sampleLaw r d m).real E := by
    unfold μ ν
    rw [measureReal_def,← he.map_eq,Measure.map_apply he.measurable (hf hE)]
    rfl
  rw [← heq,← Measure.prod_swap,measureReal_def,Measure.map_apply measurable_swap (hf hE)]
  have ht : ∀ v, μ.real {x | (v, id x) ∈ Prod.swap ⁻¹' (F ⁻¹' E)} ≤ p := by
    intro v
    have hm := (measurable_id.prodMk (measurable_const (a := v))) (hf hE)
    refine section_bound (spherical d) Jᶜ hm hp fun k => ?_
    simpa [F, Finset.mem_compl] using h (fun i => (k i,v i))
  have hb := fresh_factor_bound ν μ measurable_id (measurable_swap (hf hE)) hp ht
  change ((ν.prod μ).map id).real (Prod.swap ⁻¹' (F ⁻¹' E)) ≤ p at hb
  rw [Measure.map_id] at hb
  exact hb
end CausalEraseGatesRaiseLinearAttentionRecall
