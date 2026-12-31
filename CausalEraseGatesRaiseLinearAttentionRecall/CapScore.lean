/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.LateHit
public import CausalEraseGatesRaiseLinearAttentionRecall.Pick
public import CausalEraseGatesRaiseLinearAttentionRecall.Crossing

/-!
# From cap hits to a score gap at a retained old item
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace Matrix.Norms.Frobenius
variable {m r d : ℕ} [NeZero r] [NeZero d]
local notation "V" => EuclideanSpace ℝ (Fin r)

omit [NeZero r] [NeZero d] in
theorem readout_energy (R : Matrix (Fin r) (Fin d) ℝ) (k : Direction d) :
    ∑ b, (R *ᵥ k.val) b ^ 2 = ‖R.toEuclideanLin k.val‖^2 := by
  simp [PiLp.norm_sq_eq_of_L2]

theorem single_cap (k : Direction d) (S : Matrix (Fin r) (Fin d) ℝ)
    {p t z : ℝ}
    (hl : ∀ u : Direction r, 2*p ≤ (spherical r).real {x | t ≤ ⟪u.val,x.val⟫_ℝ})
    (hz : z ≤ t*‖S.toEuclideanLin k.val‖) :
    p ≤ ((spherical d).prod (spherical r)).real
      {w | 0 ≤ ⟪k.val,w.1.val⟫_ℝ ∧ z ≤ w.2.val ⬝ᵥ (S *ᵥ k.val)} := by
  let _ := spherical_probability d
  let _ := spherical_probability r
  obtain ⟨u,hu⟩ := unit_factor (S.toEuclideanLin k.val)
  let K := {x : Direction d | 0 ≤ ⟪k.val,x.val⟫_ℝ}
  let L := {x : Direction r | t ≤ ⟪u.val,x.val⟫_ℝ}
  refine le_trans (b := ((spherical d).prod (spherical r)).real (K ×ˢ L)) ?_
    (measureReal_mono ?_ (measure_ne_top _ _))
  · rw [measureReal_prod_prod]
    exact (by ring : p = 1/2*(2*p)).le.trans
      ((mul_le_mul_of_nonneg_left (hl u) (by norm_num : (0:ℝ) ≤ 1/2)).trans
        (mul_le_mul_of_nonneg_right (hemisphere k.val) measureReal_nonneg))
  rintro w ⟨hk,hw⟩
  refine ⟨hk,hz.trans ?_⟩
  rw [adjoint_score,LinearMap.adjoint_inner_left,real_inner_comm]
  calc
    _ ≤ ⟪u.val,w.2.val⟫_ℝ*‖S.toEuclideanLin k.val‖ :=
      mul_le_mul_of_nonneg_right hw (norm_nonneg _)
    _ = _ := by rw [mul_comm,← real_inner_smul_left,hu]

omit [NeZero r] [NeZero d] in
theorem cap_rescale {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (d m : ℕ) :
    √(a*((d:ℝ)*b^2)/m) = √(a*d/m)*b := by
  rw [show a*((d:ℝ)*b^2)/m = a*d/m*b^2 by ring,
    Real.sqrt_mul (by positivity),Real.sqrt_sq hb]

end CausalEraseGatesRaiseLinearAttentionRecall
