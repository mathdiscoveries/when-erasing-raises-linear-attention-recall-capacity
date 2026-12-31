/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.LinearDeviation

/-!
# Uniform linear tails for the danger lists of both repair modes
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
variable {q : ℕ} [NeZero q] {δ R m d L c : ℝ}
local notation "V" => EuclideanSpace ℝ (Fin q)

/-- Section 3.1, display (3.2). R denotes the sum of the two logarithms.
The list length can be any positive integer. -/
theorem list_tail (hδ : δ ∈ Set.Ioc (0:ℝ) (1/2)) (hR : 0 ≤ R) (hd : 0 < d)
    (hm : 2*m*R ≤ (1-δ)*q*d) (l : ℕ) (hl : 0 < l) (x : V)
    (hx : ‖x‖^2 ≤ l*(1+2*(δ/100))*m/d) :
    (spherical q).real {z | (l:ℝ)*(1-11*(δ/100)) ≤ ⟪x,z.val⟫_ℝ} ≤
      Real.exp (-((1+δ/2)*R)) ^ l := by
  obtain ⟨hδ,hδ'⟩ := hδ
  have hl' : 0 < (l:ℝ) := by exact_mod_cast hl
  have ht : 0 < 1 - 11*(δ/100) := by linarith
  have he : (1+2*(δ/100))*(1+δ/2)*(1-δ) ≤ (1-11*(δ/100))^2 := by
    linarith [sq_nonneg δ,show 0 ≤ δ^3 by positivity]
  rw [← Real.exp_nat_mul, mul_neg]
  refine deviation_upper x (mul_pos hl' ht) ?_
  have h := mul_le_mul_of_nonneg_right hm
    (show 0 ≤ (l:ℝ)^2*(1+2*(δ/100))*(1+δ/2) by positivity)
  have h' := mul_le_mul_of_nonneg_right he (show 0 ≤ (l:ℝ)^2*q*d by positivity)
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 2)) (by positivity)) ?_
  apply le_of_mul_le_mul_right _ hd
  rw [mul_right_comm _ _ d, mul_assoc 2, div_mul_cancel₀ _ hd.ne']
  linarith

theorem danger_tail (hδ : δ ∈ Set.Ioc (0:ℝ) (1/2)) (hR : 0 ≤ R) (hd : 0 < d)
    (hm : 2*m*R ≤ (1-δ)*q*d) (hm' : 0 ≤ m) (x : V)
    (hx : ‖x‖^2 ≤ (1+δ/100)*m/d) :
    (spherical q).real {z | 1-11*(δ/100) ≤ ⟪x,z.val⟫_ℝ} ≤ Real.exp (-((1+δ/2)*R)) := by
  have he : ‖x‖^2 ≤ (↑(1:ℕ):ℝ)*(1+2*(δ/100))*m/d := by
    norm_num
    refine hx.trans ?_
    gcongr
    linarith [hδ.1]
  simpa using list_tail hδ hR hd hm 1 (by decide) x he

theorem diagonal_tail (hδ : δ ∈ Set.Ioc (0:ℝ) (1/2)) (hL : 0 ≤ L) (hd : 0 < d)
    (hm : 2*m*L ≤ q*d) (hc : c ≤ (δ/100)^2/2) (x : V)
    (hx : ‖x‖^2 ≤ (1+δ/100)*m/d) :
    (spherical q).real {z | ⟪x,z.val⟫_ℝ ≤ -(δ/100)} ≤ Real.exp (-(c*L)) := by
  obtain ⟨hδ,hδ'⟩ := hδ
  apply deviation_lower x (by positivity)
  have hp : 2*‖x‖^2*L ≤ (1+δ/100)*q := by
    have he := mul_le_mul_of_nonneg_right ((le_div_iff₀ hd).mp hx)
      (show 0 ≤ 2*L by positivity)
    apply le_of_mul_le_mul_right _ hd
    linarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ 1+δ/100 by positivity)]
  have ht : 2*‖x‖^2*L ≤ 2*q := hp.trans
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  linarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ 2*‖x‖^2*L by positivity),
    mul_le_mul_of_nonneg_right ht (sq_nonneg (δ/100))]

theorem large_tail (hδ : δ ∈ Set.Ioc (0:ℝ) (1/2)) (hL : 0 ≤ L) (hd : 0 < d)
    (hm : 2*m*L ≤ q*d) (x : V) (hx : ‖x‖^2 ≤ (1+δ/100)*m/d) :
    (spherical q).real {z | 1.5 ≤ |⟪x,z.val⟫_ℝ|} ≤ 2 * Real.exp (-(2.2*L)) := by
  obtain ⟨hδ,hδ'⟩ := hδ
  apply deviation_abs x (by norm_num)
  have he := mul_le_mul_of_nonneg_right ((le_div_iff₀ hd).mp hx)
    (show 0 ≤ 2*L by positivity)
  apply le_of_mul_le_mul_right _ hd
  linarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ 1+δ/100 by positivity),
    mul_le_mul_of_nonneg_right hδ' (show 0 ≤ (q:ℝ)*d by positivity),
    show 0 ≤ (q:ℝ)*d by positivity]

end CausalEraseGatesRaiseLinearAttentionRecall
