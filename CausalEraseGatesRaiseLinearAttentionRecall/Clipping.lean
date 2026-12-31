/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Frobenius
public import CausalEraseGatesRaiseLinearAttentionRecall.Means
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Bias of the bounded erase coefficient
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
variable {d : ℕ} [NeZero d]

/-- Section 3.7, (3.12). The expectation error is entrywise. -/
theorem clipped_mean (D : Matrix (Fin d) (Fin d) ℝ) (hD : Dᵀ = D) {s a β : ℝ}
    (hs : 8 ≤ s) (ha : 0 ≤ a) (hf : √((Dᵀ*D).trace) ≤ 2*a)
    (hβ : β = s^2*d*a) (hu : 2*β ≤ 1) (i j : Fin d) :
    let K := (β/d) • (1 : Matrix (Fin d) (Fin d) ℝ) + D
    let b := fun x : Direction d =>
      (d:ℝ)*(d+2)/2*(x.val ⬝ᵥ (K *ᵥ x.val)) - (d:ℝ)/2*K.trace
    |K i j - ∫ x : Direction d,
      (if b x ∈ Set.Icc (0:ℝ) 1 then b x else 0) * x.val i * x.val j ∂spherical d| ≤
      4 * Real.exp (-s/4) * (((d:ℝ)*(d+2)/2 + (d:ℝ)/2*√d)*√((Kᵀ*K).trace)) := by
  let _ := spherical_probability d
  intro K b
  let E := {x | b x ∈ Set.Icc (0:ℝ) 1}
  let f := fun x : Direction d => b x * x.val i * x.val j
  have hk : K.IsSymm := by
    unfold IsSymm K
    rw [transpose_add,transpose_smul,transpose_one,hD]
  have hb : Continuous b := by
    simp only [b,mulVec,dotProduct]
    fun_prop
  have hm : MeasurableSet E := hb.measurable measurableSet_Icc
  have hi : Integrable f (spherical d) := sphere_integrable (by unfold f; fun_prop)
  have he : (spherical d).real Eᶜ ≤ 4 * Real.exp (-s/4) := by
    refine (measureReal_mono ?_).trans (erase_range D hD hs ha hf hβ)
    intro x hx
    change β/2 < |b x - β|
    by_contra! hn
    obtain ⟨hp,hq,_⟩ := no_clipping hn hu
    exact hx (show b x ∈ Set.Icc (0:ℝ) 1 from ⟨hp,hq.trans hu⟩)
  have eq : (fun x : Direction d =>
      (if b x ∈ Set.Icc (0:ℝ) 1 then b x else 0) * x.val i * x.val j) = E.indicator f := by
    funext x
    by_cases h : b x ∈ Set.Icc (0:ℝ) 1 <;> simp only [Set.indicator,E,f,Set.mem_ofPred_eq,h,ite_true,ite_false,zero_mul]
  rw [eq,integral_indicator hm,← erase_mean K hk i j,← Real.norm_eq_abs]
  refine (norm_integral_sub_setIntegral_le
    (Eventually.of_forall (fun x => raw_envelope K x i j)) hm hi).trans ?_
  exact mul_le_mul_of_nonneg_right he (by positivity)

end CausalEraseGatesRaiseLinearAttentionRecall
