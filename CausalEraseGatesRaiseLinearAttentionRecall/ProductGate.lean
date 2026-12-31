/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.ProductEmbedding

/-!
# Clipped gate estimates at a fixed epoch design
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
variable {d T : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ} {s η β : ℝ}

/-- Link the clipped gate in (3.12) to both its exceptional probability
and the entrywise error of its mean. -/
theorem product_gate (hH : H.IsHermitian) (hf : √((Hᵀ*H).trace) ≤ η) (hu : η ≤ 1/2)
    (hT : 0 < T) (hs : 8 ≤ s) (hβ : β = s^2*d*(η/T)) (hb : 2*β ≤ 1) :
    let A := (1-β/d) • cfc (fun x : ℝ => (1-x)^((1:ℝ)/T)) H
    let K := 1-A
    let f := fun x : Direction d =>
      (d:ℝ)*(d+2)/2*(x.val ⬝ᵥ (K *ᵥ x.val)) - (d:ℝ)/2*K.trace
    let b := fun x => if f x ∈ Set.Icc (0:ℝ) 1 then f x else 0
    let B := ∫ x : Direction d, b x • vecMulVec x.val x.val ∂spherical d
    Measurable b ∧ (∀ x, b x ∈ Set.Icc (0:ℝ) 1) ∧
    (spherical d).real {x | 2*β < b x} ≤ 4*exp (-s/4) ∧
    ∀ i j, |(1-A-B) i j| ≤
      4 * exp (-s/4) * (((d:ℝ)*(d+2)/2 + (d:ℝ)/2*√d)*√((Kᵀ*K).trace)) := by
  let _ := spherical_probability d
  have hη := (Real.sqrt_nonneg _).trans hf
  have hp : 0 ≤ β := hβ.symm ▸ (show 0 ≤ s^2*d*(η/T) by positivity)
  intro A K f b B
  let D := K - (β/d) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hk : (β/d) • (1 : Matrix (Fin d) (Fin d) ℝ) + D = K := add_sub_cancel _ _
  obtain ⟨ht,hn,_⟩ := erase_residual hH hf hu hT (show β ∈ Set.Icc (0:ℝ) 1 from ⟨hp,by linarith⟩)
  have hm : Measurable f := by
    apply Continuous.measurable
    simp only [f,mulVec,dotProduct]
    fun_prop
  have hbm : Measurable b := Measurable.ite (hm measurableSet_Icc) hm measurable_const
  have hbt (x) : b x ∈ Set.Icc (0:ℝ) 1 := by
    unfold b
    split
    · assumption
    exact ⟨le_rfl,zero_le_one⟩
  refine ⟨hbm,hbt,?_,fun i j => ?_⟩
  · have h := erase_range D ht hs (by positivity) hn hβ
    dsimp only at h
    rw [hk] at h
    refine (measureReal_mono ?_).trans h
    intro x hx
    change 2*β < b x at hx
    change β/2 < |f x - β|
    unfold b at hx
    split at hx
    · exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    linarith
  have h := clipped_mean D ht hs (by positivity) hn hβ hb i j
  dsimp only at h
  rw [hk] at h
  change |K i j - B i j| ≤ _
  unfold B
  rw [matrix_entry (factor_integrable hbm hbt).2]
  simp only [Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,← mul_assoc]
  simpa only [← mul_assoc] using h
end CausalEraseGatesRaiseLinearAttentionRecall
