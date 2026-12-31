/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.ProductConcentration

/-!
# Simultaneous finite product estimates for the clipped quadratic erase gate
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.Frobenius
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r d T : ℕ} [NeZero d]
    {H : Matrix (Fin d) (Fin d) ℝ} {δ s η β a : ℝ}
local notation "p₀" => (4*exp (-s/4) + (√2*exp (-s/4) + √2*exp (-s/4)))

set_option maxHeartbeats 500000 in
/-- The product claim in (3.12) for deterministic M and z and independent
spherical keys. Both errors retain the entrywise clipping allowance. -/
theorem product_finite (M : Matrix (Fin r) (Fin d) ℝ) (z : Direction d)
    (l : List ι) (hl : l.Nodup) (hq : l.length ≤ T)
    (hH : H.IsHermitian) (hf : √((Hᵀ*H).trace) ≤ η) (hu : η ≤ 1/2) (hT : 0 < T)
    (hs : 8 ≤ s) (hβ : β = s^2*d*(η/T)) (hb : 2*β ≤ 1)
    (hd : 0 < δ) (hsd : s ≤ d*δ^2)
    (ha : 0 < a) (h₀ : 2*β*(δ*‖M‖)*(2*1) ≤ a/4)
    (h₁ : (l.length:ℝ)*((2*β*(δ*‖M‖)*(2*1))^2 + p₀*(2*‖M‖)^2) ≤ (a/4)^2)
    (h₂ : (l.length:ℝ)*((2*β*(δ*‖M‖)*(2*δ))^2 + p₀*(2*‖M‖)^2) ≤ (a*δ/4)^2) :
    let A := (1-β/d) • cfc (fun x : ℝ => (1-x)^((1:ℝ)/T)) H
    let K := 1-A
    let f := fun x : Direction d =>
      (d:ℝ)*(d+2)/2*(x.val ⬝ᵥ (K *ᵥ x.val)) - (d:ℝ)/2*K.trace
    let b := fun x => if f x ∈ Set.Icc (0:ℝ) 1 then f x else 0
    let e := 4 * exp (-s/4) * (((d:ℝ)*(d+2)/2 + (d:ℝ)/2*√d)*√((Kᵀ*K).trace))
    let D := fun x : ι → Direction d =>
      M*(l.map fun j => 1 - b (x j) • vecMulVec (x j).val (x j).val).prod - M*A^l.length
    (Measure.pi fun _ : ι => spherical d).real {x |
      a*s + 2*T*‖M‖*(d*e) ≤ ‖D x‖ ∨
      a*δ*s + 2*T*‖M‖*(d*e) ≤ ‖(D x).toEuclideanLin z.val‖} ≤
      2*((exp (1-s) + l.length*p₀)*exp (5/16)) := by
  let _ := spherical_probability d
  intro A K f b e D
  have hη := (Real.sqrt_nonneg _).trans hf
  have hp : β ∈ Set.Icc (0:ℝ) 1 := ⟨by rw [hβ]; positivity,by linarith⟩
  obtain ⟨hm,ht,htail,hmean⟩ := product_gate hH hf hu hT hs hβ hb
  have he : 0 ≤ e := by unfold e; positivity
  have hu' : 2*β*(δ*‖M‖)*(2*δ) ≤ a*δ/4 := by
    convert mul_le_mul_of_nonneg_right h₀ hd.le using 1 <;> ring
  have hM := product_concentration rfl M l hl hq hH (hf.trans hu) hT hp hm ht htail
    hd.le hsd (Or.inl ⟨rfl,rfl⟩) he ha h₀ h₁ hmean
  have hZ := product_concentration rfl M l hl hq hH (hf.trans hu) hT hp hm ht htail
    hd.le hsd (Or.inr ⟨(projector_frob z).le,rfl⟩) he (mul_pos ha hd) hu' h₂ hmean
  simp only [Matrix.mul_one] at hM
  simp only [projector_test] at hZ
  conv_rhs => rw [two_mul]
  exact (measureReal_union_le _ _).trans (add_le_add hM hZ)
end CausalEraseGatesRaiseLinearAttentionRecall
