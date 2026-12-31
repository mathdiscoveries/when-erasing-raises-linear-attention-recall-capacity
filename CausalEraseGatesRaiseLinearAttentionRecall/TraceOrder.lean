/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic.NoncommRing

/-!
# Comparison of trace weights for bounded symmetric increments
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {A B X Y P : Matrix ι ι ℝ}

omit [Nonempty ι] in
theorem trace_order (h : A ≤ B) (hp : 0 ≤ P) : (A * P).trace ≤ (B * P).trace := by
  obtain ⟨D,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp
  have hd := ((sub_nonneg.mpr h).posSemidef.mul_mul_conjTranspose_same D).trace_nonneg
  rw [← sub_nonneg,← trace_sub,← Matrix.sub_mul,trace_mul_cycle',← Matrix.mul_assoc]
  exact hd

omit [Nonempty ι] in
theorem trace_square_sub (hx : X.IsHermitian) (hy : Y.IsHermitian) (hp : 0 ≤ P) :
    ((X-Y)^2 * P).trace ≤ 2 * ((X^2 * P).trace + (Y^2 * P).trace) := by
  have he : (X-Y)^2 ≤ (X^2 + Y^2) + (X^2 + Y^2) := by
    rw [← sub_nonneg,show (X^2+Y^2)+(X^2+Y^2)-(X-Y)^2 = (X+Y)^2 by noncomm_ring,
      sq]
    have e := (posSemidef_conjTranspose_mul_self (X+Y)).nonneg
    rw [(hx.add hy).eq] at e
    exact e
  have h := trace_order he hp
  simp only [Matrix.add_mul,trace_add] at h
  linarith

/-- Weighting the variance along with each increment allows it to be
absorbed after integration over a fresh coordinate. -/
theorem compensated_square (hx : X.IsHermitian) (hs : ‖X‖ ≤ 1/32) :
    (X + (16:ℝ) • X^2)^2 ≤ (3:ℝ) • X^2 := by
  have h : ∀ x ∈ spectrum ℝ X, (x+16*x^2)^2 ≤ 3*x^2 := by
    intro x hx'
    have he := (spectrum.norm_le_norm_of_mem hx').trans hs
    rw [Real.norm_eq_abs,abs_le] at he
    rw [show (x+16*x^2)^2 = (1+16*x)^2*x^2 by ring]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    nlinarith [he.1,he.2]
  have hX := hx.isSelfAdjoint
  have e := cfc_mono (a := X) (f := fun x : ℝ => (x+16*x^2)^2)
    (g := fun x => 3*x^2) h
  rw [cfc_pow ..,cfc_add ..,cfc_id' ℝ X hX,cfc_const_mul ..,cfc_pow_id (R := ℝ) X 2 hX,cfc_const_mul ..,cfc_pow_id (R := ℝ) X 2 hX] at e
  exact e
end CausalEraseGatesRaiseLinearAttentionRecall
