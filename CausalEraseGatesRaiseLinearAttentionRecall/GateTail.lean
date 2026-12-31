/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.BilinearTail
public import CausalEraseGatesRaiseLinearAttentionRecall.Centered
public import CausalEraseGatesRaiseLinearAttentionRecall.Readout

/-!
# Single-step deviations of the repair coefficients
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
variable {r d : ℕ} [NeZero r] [NeZero d]

/-- Section 3.2, write range in (3.5), with s standing for the logarithmic multiplier. -/
theorem write_range (G : Matrix (Fin r) (Fin d) ℝ) {s Γ T : ℝ}
    (hs : 0 ≤ s) (hT : 0 < T) (hΓ : √((Gᵀ*G).trace) ≤ Γ) :
    let Q := (r:ℝ)*d
    let A := √Q*Γ/T
    ((spherical d).prod (spherical r)).real {z |
      4 + s*A - Q/T*(z.2.val ⬝ᵥ (G *ᵥ z.1.val)) ∉ Set.Icc 4 (4 + 2*s*A)} ≤
      2 * (√2 * Real.exp (-(s/√2))) := by
  let _ := spherical_probability r
  let _ := spherical_probability d
  intro Q A
  refine le_trans (measureReal_mono ?_) (bilinear_tail G (s/√2))
  intro z hz
  let x := z.2.val ⬝ᵥ (G *ᵥ z.1.val)
  have hQ : 0 ≤ Q := by unfold Q; positivity
  change 4 + s*A - Q/T*x ∉ Set.Icc 4 (4 + 2*s*A) at hz
  change s/√2*√((Gᵀ*G).trace) < √(Q/2)*|x|
  contrapose! hz
  replace hz := hz.trans (mul_le_mul_of_nonneg_left hΓ (by positivity))
  rw [Real.sqrt_div hQ,div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_le_div_iff_of_pos_right (by positivity)] at hz
  have h : |Q/T*x| ≤ s*A := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ Q/T),div_mul_eq_mul_div]
    unfold A
    rw [← mul_div_assoc,div_le_div_iff_of_pos_right hT]
    calc
      Q*|x| = √Q*(√Q*|x|) := by rw [← mul_assoc,Real.mul_self_sqrt hQ]
      _ ≤ √Q*(s*Γ) := mul_le_mul_of_nonneg_left hz (by positivity)
      _ = _ := by ring
  exact ⟨by linarith [(abs_le.mp h).2],by linarith [(abs_le.mp h).1]⟩

/-- Isolate the deterministic shrinkage term before applying the centered quadratic bound. -/
theorem raw_erase (D : Matrix (Fin d) (Fin d) ℝ) (β : ℝ) (x : Direction d) :
    let K := (β/d) • (1 : Matrix (Fin d) (Fin d) ℝ) + D
    (d:ℝ)*(d+2)/2*(x.val ⬝ᵥ (K *ᵥ x.val)) - (d:ℝ)/2*K.trace =
      β + D.trace + (d:ℝ)*(d+2)/2*(x.val ⬝ᵥ (D *ᵥ x.val) - D.trace/d) := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  dsimp only
  rw [add_mulVec,smul_mulVec,one_mulVec,dotProduct_add,dotProduct_smul,unit_dot,
    trace_add,trace_smul,trace_one,Fintype.card_fin,smul_eq_mul,smul_eq_mul]
  field_simp
  ring

/-- Section 3.7, raw gate before the fallback to zero. -/
theorem erase_deviation (D : Matrix (Fin d) (Fin d) ℝ) (hD : Dᵀ = D) (s β a : ℝ)
    (h : |D.trace| + ((d:ℝ)+2)/2*(s*√((Dᵀ*D).trace)) ≤ a) :
    let K := (β/d) • (1 : Matrix (Fin d) (Fin d) ℝ) + D
    (spherical d).real {x |
      a < |(d:ℝ)*(d+2)/2*(x.val ⬝ᵥ (K *ᵥ x.val)) - (d:ℝ)/2*K.trace - β|}
      ≤ 4 * Real.exp (-s/4) := by
  let _ := spherical_probability d
  intro K
  refine le_trans (measureReal_mono ?_) (centered_tail D hD s)
  intro x hx
  let y := x.val ⬝ᵥ (D *ᵥ x.val) - D.trace/d
  change a < |(d:ℝ)*(d+2)/2*(x.val ⬝ᵥ (K *ᵥ x.val)) - (d:ℝ)/2*K.trace - β| at hx
  unfold K at hx
  rw [raw_erase D β x] at hx
  change s*√((Dᵀ*D).trace)/d < |y|
  contrapose! hx
  have hd : 0 < (d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hb : |D.trace + (d:ℝ)*(d+2)/2*y| ≤ a := by
    refine (abs_add_le _ _).trans (le_trans (add_le_add le_rfl ?_) h)
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (d:ℝ)*(d+2)/2)]
    exact (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (d:ℝ)*(d+2)/2)).trans_eq
      (by field_simp)
  rw [add_assoc,add_sub_cancel_left]
  exact hb

end CausalEraseGatesRaiseLinearAttentionRecall
