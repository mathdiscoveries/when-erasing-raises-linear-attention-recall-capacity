/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import CausalEraseGatesRaiseLinearAttentionRecall.RootScalar
public import CausalEraseGatesRaiseLinearAttentionRecall.Spectral

/-!
# Fractional corrections, partial products and exact recovery of the target power
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix
variable {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}

theorem spectral_bound (hH : H.IsHermitian) (f : ℝ → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ x ∈ spectrum ℝ H, |f x| ≤ C*|x|) :
    √(((cfc f H)ᵀ*cfc f H).trace) ≤ C * √((Hᵀ*H).trace) := by
  have he := spectral_squares hH id
  rw [cfc_id ℝ H hH.isSelfAdjoint] at he
  rw [spectral_squares hH,he,← Real.sqrt_sq hc,← Real.sqrt_mul (sq_nonneg _),Finset.mul_sum]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := pow_le_pow_left₀ (abs_nonneg _) (hb _ (hH.eigenvalues_mem_spectrum_real i)) 2
  rwa [mul_pow,sq_abs,sq_abs] at hi

theorem root_continuous {p : ℝ} :
    ContinuousOn (fun x : ℝ => (1-x)^p) (Set.Icc (-(1/2):ℝ) (1/2)) := by
  refine ContinuousOn.rpow_const (f := fun x : ℝ => 1-x) (continuousOn_const.sub continuousOn_id) fun x hx => Or.inl ?_
  linarith [hx.2]

/-- Control of the correction in (3.12), allowing the shrinkage factor or no scaling. -/
theorem root_correction (hH : H.IsHermitian) (hf : √((Hᵀ*H).trace) ≤ 1/2)
    {p a : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (ha : |a| ≤ 1) :
    let D := a • (1 - cfc (fun x : ℝ => (1-x)^p) H)
    Dᵀ = D ∧ √((Dᵀ*D).trace) ≤ 2*p*√((Hᵀ*H).trace) := by
  let f := fun x : ℝ => (1-x)^p
  have ht : ContinuousOn f (spectrum ℝ H) := root_continuous.mono (spectrum_half hH hf)
  have he : a • (1 - cfc f H) = cfc (fun x => a*(1-f x)) H := by
    rw [cfc_const_mul a (fun x => 1 - f x) H (continuousOn_const.sub ht),
      cfc_sub (fun _ => 1) f H continuousOn_const ht,cfc_const_one ℝ H hH.isSelfAdjoint]
  change (a • (1 - cfc f H))ᵀ = a • (1 - cfc f H) ∧
    √(((a • (1 - cfc f H))ᵀ * (a • (1 - cfc f H))).trace) ≤ _
  rw [he]
  constructor
  · rw [← conjTranspose_eq_transpose_of_trivial]
    exact (cfc_predicate _ H : IsSelfAdjoint (cfc (fun x => a*(1-f x)) H))
  apply spectral_bound hH _ (mul_nonneg (by norm_num) hp.1)
  intro x hx
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans
    (root_scalar hp (abs_le.mpr (spectrum_half hH hf hx)))

/-- The contraction outside the fractional power must also be raised to the elapsed length. -/
theorem partial_power (hH : H.IsHermitian) (hf : √((Hᵀ*H).trace) ≤ 1/2)
    (a : ℝ) (T q : ℕ) :
    (a • cfc (fun x : ℝ => (1-x)^((1:ℝ)/T)) H)^q =
      a^q • cfc (fun x : ℝ => (1-x)^((q:ℝ)/T)) H := by
  rw [smul_pow,← cfc_pow _ _ _ (root_continuous.mono (spectrum_half hH hf)) hH.isSelfAdjoint]
  congr 1
  apply cfc_congr
  intro x hx
  have ht := (spectrum_half hH hf hx).2
  dsimp only
  rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ 1-x),show (1:ℝ)/T*q = (q:ℝ)/T by ring]

theorem full_power (hH : H.IsHermitian) (hf : √((Hᵀ*H).trace) ≤ 1/2)
    (a : ℝ) {T : ℕ} (hT : 0 < T) :
    (a • cfc (fun x : ℝ => (1-x)^((1:ℝ)/T)) H)^T = a^T • (1-H) := by
  rw [partial_power hH hf,div_self (by positivity : (T:ℝ) ≠ 0)]
  simp only [rpow_one]
  rw [cfc_sub (fun _ => 1) (fun x => x) H,cfc_const_one ℝ H hH.isSelfAdjoint,
    cfc_id' ℝ H hH.isSelfAdjoint]

end CausalEraseGatesRaiseLinearAttentionRecall
