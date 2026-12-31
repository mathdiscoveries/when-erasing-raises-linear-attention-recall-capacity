/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Adaptive
public import CausalEraseGatesRaiseLinearAttentionRecall.Gates
public import CausalEraseGatesRaiseLinearAttentionRecall.GateTail

/-!
# Simultaneous write ranges for predictable repair matrices
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
variable {r d m : ℕ} [NeZero r] [NeZero d]

/-- Section 3.2, (3.5). Zero matrices and zero cutoffs can mark times outside write epochs. -/
theorem adaptive_write (G : Fin m → Sample r d m → Matrix (Fin r) (Fin d) ℝ)
    (hG : ∀ i x y, (∀ j, j < i → x j = y j) → G i x = G i y)
    (hm : ∀ t i j, Measurable (fun ω => G t ω i j)) (Γ T : Fin m → ℝ) {s : ℝ}
    (hs : 0 ≤ s) (hT : ∀ i, 0 < T i) (hΓ : ∀ i ω, √(((G i ω)ᵀ*G i ω).trace) ≤ Γ i) :
    let Q := (r:ℝ)*d
    let A := fun i => √Q*Γ i/T i
    (sampleLaw r d m).real {ω | ∃ i,
      4 + s*A i - Q/T i*((ω i).2.val ⬝ᵥ (G i ω *ᵥ (ω i).1.val)) ∉
      Set.Icc 4 (4 + 2*s*A i)} ≤ m * (2 * (√2 * Real.exp (-(s/√2)))) := by
  let _ := spherical_probability r
  let _ := spherical_probability d
  intro Q A
  let B := fun (i : Fin m) (M : Matrix (Fin r) (Fin d) ℝ) =>
    {z : Direction d × Direction r | 4 + s*A i - Q/T i*(z.2.val ⬝ᵥ (M *ᵥ z.1.val)) ∉
      Set.Icc 4 (4 + 2*s*A i)}
  refine adaptive_union ((spherical d).prod (spherical r)) G hG B ?_ ?_ (by positivity)
    fun i z => write_range (G i z) hs (hT i) (hΓ i z)
  · intro i M
    have h : Continuous (fun z : Direction d × Direction r =>
        4 + s*A i - Q/T i*(z.2.val ⬝ᵥ (M *ᵥ z.1.val))) := by
      simp only [mulVec,dotProduct]
      fun_prop
    exact (h.measurable measurableSet_Icc).compl
  · intro i
    have h : Measurable (fun ω : Sample r d m => 4 + s*A i -
        Q/T i*((ω i).2.val ⬝ᵥ (G i ω *ᵥ (ω i).1.val))) := by
      refine measurable_const.sub (measurable_const.mul ?_)
      exact Finset.measurable_fun_sum Finset.univ fun a _ =>
        (value_coord i a).mul (Finset.measurable_fun_sum Finset.univ fun c _ =>
          (hm i a c).mul (key_coord i c))
    exact (h measurableSet_Icc).compl

end CausalEraseGatesRaiseLinearAttentionRecall
