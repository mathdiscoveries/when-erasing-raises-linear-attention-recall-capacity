/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.WritesOn
public import CausalEraseGatesRaiseLinearAttentionRecall.FreshImage

/-!
# Energy ceilings for the retained readouts
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
variable {r d m : ℕ} [NeZero r] [NeZero d] {a u s : ℝ}

omit [NeZero r] [NeZero d] in
/-- Replace the random error in the image bound by a deterministic common numerator. -/
theorem energy_ceiling {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    {U V X : ℝ} (hu : ‖M‖ ≤ U) (hv : (Mᵀ*M).trace ≤ V) (hs : 0 ≤ s)
    (hx : |X - (Mᵀ*M).trace/q| ≤ s * (‖M‖ * √((Mᵀ*M).trace))/q) :
    X ≤ (V + s * (U * √V))/q := by
  rw [add_div,add_comm]
  apply sub_le_iff_le_add.mp
  refine (sub_le_sub_left (div_le_div_of_nonneg_right hv (by positivity : 0 ≤ (q:ℝ))) X).trans
    ((abs_le.mp hx).2.trans ?_)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul hu (sqrt_le_sqrt hv) (sqrt_nonneg _) ((norm_nonneg _).trans hu))
    hs) (by positivity)

/-- The H2 estimates used for list lengths also apply when a single index is removed. -/
theorem retained_energy (I : Finset (Fin m)) (i : Fin m) (hi : i ∉ I)
    {U V : ℝ} (hs : 0 ≤ s) :
    (sampleLaw r d m).real {x |
      let M := writesOn I x
      let W := V + s * (U * √V)
      ¬ (‖M‖ ≤ U → (Mᵀ*M).trace ≤ V →
        (∑ b, (M *ᵥ (x i).1.val) b ^ 2) ≤ W/d ∧
        (∑ b, (Mᵀ *ᵥ (x i).2.val) b ^ 2) ≤ W/r)} ≤ 8 * exp (-s/4) := by
  let _ := spherical_probability r
  let _ := spherical_probability d
  let _ := sampleLaw_probability r d m
  let M := writesOn (r := r) (d := d) I
  have hc : Continuous M := writes_continuous _
  have h1 := fresh_image i M hc (writes_fixed hi) Prod.fst continuous_fst measurePreserving_fst hs
  have h2 := fresh_image i (fun x => (M x)ᵀ) hc.matrix_transpose
    (fun x y he => congrArg transpose (writes_fixed hi x y he))
    Prod.snd continuous_snd measurePreserving_snd hs
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add h1 h2).trans (by linarith)))
  intro x hx
  simp only [Set.mem_union,Set.mem_ofPred_eq]
  by_contra! hn
  apply hx
  intro hu hv
  refine ⟨energy_ceiling (M x) hu hv hs hn.1,energy_ceiling (M x)ᵀ ?_ ?_ hs hn.2⟩
  · rw [transpose_norm]
    exact hu
  · rw [transpose_transpose,trace_mul_comm]
    exact hv
end CausalEraseGatesRaiseLinearAttentionRecall
