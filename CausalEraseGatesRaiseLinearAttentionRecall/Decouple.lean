/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Refresh

/-!
# Decoupling an increment by integration over a pair of samples
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
  (μ : Measure α) [IsProbabilityMeasure μ]

theorem pair_integral {f : α → ℝ} {g : α × α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g (μ.prod μ))
    (h : ∀ u v, f u + f v ≤ g (u,v) + g (v,u)) :
    (∫ u, f u ∂μ) ≤ ∫ u, ∫ v, g (u,v) ∂μ ∂μ := by
  have h₁ := (measurePreserving_fst (μ := μ) (ν := μ)).integrable_comp_of_integrable hf
  have h₂ := (measurePreserving_snd (μ := μ) (ν := μ)).integrable_comp_of_integrable hf
  have hi := integral_mono (h₁.add h₂) (hg.add hg.swap) (fun z => h z.1 z.2)
  simp only [Pi.add_apply] at hi
  rw [integral_add h₁ h₂,integral_add hg hg.swap] at hi
  change (∫ z, f z.1 ∂μ.prod μ) + (∫ z, f z.2 ∂μ.prod μ) ≤
    (∫ z, g z ∂μ.prod μ) + (∫ z, g z.swap ∂μ.prod μ) at hi
  rw [integral_prod_swap,integral_prod (fun z => f z.1) h₁,integral_prod_symm (fun z => f z.2) h₂, integral_prod _ hg] at hi
  simp at hi
  linarith

/-- Hold all other coordinates fixed and average the two possible
choices for the distinguished summand. -/
theorem decouple (i : ι) {f : (ι → α) → ℝ} {g : (ι → α) × α → ℝ}
    (hf : Integrable f (Measure.pi fun _ : ι => μ))
    (hg : Integrable g ((Measure.pi fun _ : ι => μ).prod μ))
    (hfi : ∀ x, Integrable (fun u => f (Function.update x i u)) μ)
    (hgi : ∀ x, Integrable (fun z : α × α => g (Function.update x i z.1,z.2)) (μ.prod μ))
    (h : ∀ x u v, f (Function.update x i u) + f (Function.update x i v) ≤
      g (Function.update x i u,v) + g (Function.update x i v,u)) :
    (∫ x, f x ∂(Measure.pi fun _ : ι => μ)) ≤
      ∫ x, ∫ v, g (x,v) ∂μ ∂(Measure.pi fun _ : ι => μ) := by
  let F := fun x => ∫ v, g (x,v) ∂μ
  have hF : Integrable F (Measure.pi fun _ : ι => μ) := hg.integral_prod_left
  suffices hi : (∫ x, (f x - F x) ∂(Measure.pi fun _ : ι => μ)) ≤ 0 by
    rw [integral_sub hf hF] at hi
    exact sub_nonpos.mp hi
  rw [integral_refresh μ i (f := fun x => f x - F x) (hf.sub hF)]
  apply integral_nonpos
  intro x
  change (∫ u, (f (Function.update x i u) - F (Function.update x i u)) ∂μ) ≤ 0
  rw [integral_sub (hfi x) (hgi x).integral_prod_left]
  exact sub_nonpos.mpr (pair_integral μ (hfi x) (hgi x) (h x))
end CausalEraseGatesRaiseLinearAttentionRecall
