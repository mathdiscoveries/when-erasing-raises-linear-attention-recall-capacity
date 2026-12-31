/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.FactorPrefix
public import CausalEraseGatesRaiseLinearAttentionRecall.OrderedConcentration

/-!
# The centered sum in the ordered product deviation
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
variable {ι α E : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  (μ : Measure α) [IsProbabilityMeasure μ] {r d : ℕ}

/-- The two tests in (3.12) share this centered sum. The tail bounds
need only be established for a deterministic prefix within the norm cutoff. -/
theorem centered_product (M : Matrix (Fin r) (Fin d) ℝ)
    (F : Matrix (Fin r) (Fin d) ℝ →L[ℝ] E)
    (A : Matrix (Fin d) (Fin d) ℝ) (l : List ι) (hl : l.Nodup)
    {Y : α → Matrix (Fin d) (Fin d) ℝ} (hm : Measurable Y) (hi : Integrable Y μ)
    {C : Matrix (Fin d) (Fin d) ℝ} (hc : C = ∫ z, Y z ∂μ)
    (hN : ∀ (x : ι → α) (i : Fin l.length),
      let P := M*((l.take i.val).map fun j => 1 - Y (x j)).prod
      √((Pᵀ*P).trace) ≤ √((Mᵀ*M).trace))
    {a p B u : ℝ} (ha : 0 < a) (hp : 0 ≤ p) (hu : u ≤ a/4)
    (hv : (l.length:ℝ)*(u^2+p*B^2) ≤ (a/4)^2)
    (hb : ∀ (N : Matrix (Fin r) (Fin d) ℝ), √((Nᵀ*N).trace) ≤ √((Mᵀ*M).trace) → ∀ q ≤ l.length,
      (∀ t, ‖F (N * Y t * A^q)‖ ≤ B) ∧ μ.real {t | u < ‖F (N * Y t * A^q)‖} ≤ p)
    (s : ℝ) :
    (Measure.pi fun _ : ι => μ).real {x | a*s ≤ ‖F (∑ i : Fin l.length,
      M*((l.take i.val).map fun j => 1 - Y (x j)).prod *
        (Y (x l[i.val]) - C) * A^(l.length-(i.val+1)))‖} ≤
      (exp (1-s) + l.length*p) * exp (5/16) := by
  subst C
  let N (i : Fin l.length) (x : ι → α) := M*((l.take i.val).map fun j => 1 - Y (x j)).prod
  let q (i : Fin l.length) := l.length-(i.val+1)
  let Z (i : Fin l.length) (x : ι → α) :=
    F (N i x * (Y (x (l.get i)) - ∫ z, Y z ∂μ) * A^(q i))
  have hZ (i) : Measurable (Z i) := F.continuous.measurable.comp
    (factor_mul_measurable (factor_mul_measurable (factor_prefix_measurable M hm (l.take i.val))
      ((hm.comp (measurable_pi_apply (l.get i))).sub measurable_const)) measurable_const)
  have hf (i) (x y : ι → α) (h : ∀ j ≤ i, x (l.get j) = y (l.get j)) : Z i x = Z i y := by
    unfold Z N
    rw [factor_prefix_local M Y l i x y (fun j hj => h j hj.le),h i le_rfl]
  have he : Function.Injective l.get := fun _ _ h => hl.get_inj_iff.mp h
  simp only [map_sum]
  refine ordered_concentration μ l.get he Z hZ hf ha hp hu hv ?_ s
  intro i x
  obtain ⟨h₁,h₂⟩ := hb (N i x) (hN x i) (q i) (Nat.sub_le _ _)
  refine ⟨fun t => F (N i x * Y t * A^(q i)),F.continuous.measurable.comp
    (factor_mul_measurable (factor_mul_measurable measurable_const hm) measurable_const),h₁,h₂,fun t => ?_⟩
  have hn : N i (Function.update x (l.get i) t) = N i x :=
    factor_prefix_local M Y l i _ _ fun j hj => Function.update_of_ne (he.ne hj.ne) _ _
  unfold Z
  rw [hn,Function.update_self,factor_center F _ _ hi]
end CausalEraseGatesRaiseLinearAttentionRecall
