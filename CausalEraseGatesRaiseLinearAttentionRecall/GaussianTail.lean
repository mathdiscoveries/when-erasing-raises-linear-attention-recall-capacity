/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.GaussianSum

/-!
# Upper tail of squared length from a diagonal subgaussian estimate
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
variable {Ω ι : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [BorelSpace Ω]
    [CompactSpace Ω] [SecondCountableTopology Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [Fintype ι]

theorem gaussian_tail {z : ι → Ω → ℝ} (hz : ∀ i, Continuous (z i))
    {v : ι → ℝ} {B θ : ℝ} (hv : ∀ i, v i ∈ Set.Icc 0 B)
    (hθ : 0 < θ) (ht : 2*θ*B ≤ 1/2)
    (h : ∀ t : ι → ℝ, (∫ x, Real.exp (∑ i, t i*z i x) ∂μ) ≤
      Real.exp (∑ i, v i/2*(t i)^2)) (s : ℝ) :
    μ.real {x | s ≤ ∑ i, (z i x)^2} ≤
      Real.exp (θ*((1+4*θ*B)*(∑ i, v i)-s)) := by
  have ha (i) : 4*(θ*v i/2) ≤ 1/2 := by
    linarith [mul_le_mul_of_nonneg_left (hv i).2 hθ.le]
  have hh (t : ι → ℝ) : (∫ x, Real.exp (0 + ∑ i, t i*(√θ*z i x)) ∂μ) ≤
      Real.exp (0 + ∑ i, θ*v i/2*(t i)^2) := by
    simp_rw [zero_add,← mul_assoc]
    refine (h (fun i => t i*√θ)).trans_eq ?_
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow,Real.sq_sqrt hθ.le]
    ring
  have H := gaussian_sum (z := fun i x => √θ*z i x) (by intro i; fun_prop)
    (a := fun i => θ*v i/2) ha Finset.univ (g := fun _ => 0) continuous_const hh
  simp only [zero_add,mul_pow,Real.sq_sqrt hθ.le,← Finset.mul_sum] at H
  let F (x : Ω) := Real.exp (θ*∑ i, (z i x)^2)
  have hi : Integrable F μ :=
    (show Continuous F by unfold F; fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  apply le_of_mul_le_mul_left _ (Real.exp_pos (θ*s))
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (Real.exp_pos _).le).trans
    ((mul_meas_ge_le_integral_of_nonneg (f := F)
      (.of_forall fun _ => (Real.exp_pos _).le) hi _).trans (H.trans ?_))
  · exact fun _ hx => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hθ.le)
  rw [← Real.exp_add,Real.exp_le_exp,show θ*s+θ*((1+4*θ*B)*(∑ i,v i)-s) =
    θ*(1+4*θ*B)*(∑ i,v i) by ring,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hvi := hv i
  calc
    _ = θ*v i*(1+4*θ*v i) := by ring
    _ ≤ θ*v i*(1+4*θ*B) := by have := hvi.1; gcongr; exact hvi.2
    _ = _ := by ring

end CausalEraseGatesRaiseLinearAttentionRecall
