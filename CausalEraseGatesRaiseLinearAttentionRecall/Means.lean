/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Coordinates
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Mean correction matrices for bilinear writes and quadratic erasure
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
variable {r d : ℕ} [NeZero r] [NeZero d]

/-- Entrywise expectation for a write correction with a fresh independent pair. -/
theorem write_mean (G : Matrix (Fin r) (Fin d) ℝ) (i : Fin r) (j : Fin d) :
    (∫ z : Direction d × Direction r,
      dotProduct z.2.val (G.mulVec z.1.val) * z.2.val i * z.1.val j
      ∂(spherical d).prod (spherical r)) = G i j / ((r:ℝ)*d) := by
  let _ := spherical_probability r
  let _ := spherical_probability d
  let μ := (spherical d).prod (spherical r)
  let f (a : Fin r) (b : Fin d) (z : Direction d × Direction r) :=
    G a b * (z.1.val b * z.1.val j * (z.2.val a * z.2.val i))
  have hf (a b) : Continuous (f a b) := by unfold f; fun_prop
  have he (z : Direction d × Direction r) :
      dotProduct z.2.val (G.mulVec z.1.val) * z.2.val i * z.1.val j =
      ∑ a, ∑ b, f a b z := by
    simp only [mulVec,dotProduct,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    unfold f
    ring
  have h (a : Fin r) : (∫ z, ∑ b, f a b z ∂μ) =
      G a j * (1/(d:ℝ) * (if a = i then 1/(r:ℝ) else 0)) := by
    rw [integral_finsetSum _ (fun b _ => (hf a b).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
    have hu (b : Fin d) : (∫ z, f a b z ∂μ) =
        G a b * ((if b = j then 1/(d:ℝ) else 0) * (if a = i then 1/(r:ℝ) else 0)) := by
      unfold μ f
      rw [integral_const_mul, integral_prod_mul (fun x : Direction d => x.val b * x.val j)
        (fun y : Direction r => y.val a * y.val i),coord_cov,coord_cov]
    simp [hu,ite_mul,mul_ite]
  simp_rw [he]
  rw [integral_finsetSum _ (fun a _ => (show Continuous (fun z => ∑ b, f a b z) from
    continuous_finsetSum _ fun b _ => hf a b).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  change (∑ a, ∫ z, ∑ b, f a b z ∂μ) = _
  simp [h,mul_ite,div_eq_mul_inv]

omit [NeZero r] in
/-- Contract the three terms of the fourth tensor against the gate matrix. -/
theorem quadratic_mean (K : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    (∫ x : Direction d, dotProduct x.val (K.mulVec x.val) * x.val i * x.val j
      ∂spherical d) = ((if i = j then K.trace else 0) + K i j + K j i) /
        ((d:ℝ)*(d+2)) := by
  let f (a b : Fin d) (x : Direction d) := K a b * (x.val a*x.val b*x.val i*x.val j)
  have hf (a b) : Continuous (f a b) := by unfold f; fun_prop
  have he (x : Direction d) : dotProduct x.val (K.mulVec x.val) * x.val i * x.val j =
      ∑ a, ∑ b, f a b x := by
    simp only [mulVec,dotProduct,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    unfold f
    ring
  have h (a : Fin d) : (∫ x, ∑ b, f a b x ∂spherical d) =
      ((if i = j then K a a else 0) + (if a = i then K a j else 0) +
        (if a = j then K a i else 0)) / ((d:ℝ)*(d+2)) := by
    rw [integral_finsetSum _ (fun b _ => sphere_integrable (hf a b))]
    simp only [f,integral_const_mul,fourth_tensor,← mul_div_assoc,mul_add,
      ← Finset.sum_div,Finset.sum_add_distrib]
    by_cases hij : i = j <;> by_cases hai : a = i <;> by_cases haj : a = j <;>
      simp [hij,hai,haj,mul_ite]
    simp [Ne.symm hij]
  simp_rw [he]
  rw [integral_finsetSum _ (fun a _ => sphere_integrable
    (continuous_finsetSum _ fun b _ => hf a b))]
  simp_rw [h]
  by_cases hij : i = j <;>
    simp [hij, ← Finset.sum_div, Finset.sum_add_distrib,trace]

omit [NeZero r] in
/-- The trace term cancels the isotropic drift in the symmetric correction. -/
theorem erase_mean (K : Matrix (Fin d) (Fin d) ℝ) (hK : K.IsSymm) (i j : Fin d) :
    (∫ x : Direction d, (((d:ℝ)*(d+2)/2) * dotProduct x.val (K.mulVec x.val) -
      (d:ℝ)/2 * K.trace) * x.val i * x.val j ∂spherical d) = K i j := by
  have hh : K j i = K i j := congrArg (fun B : Matrix (Fin d) (Fin d) ℝ => B i j) hK
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have he (x : Direction d) :
      (((d:ℝ)*(d+2)/2) * dotProduct x.val (K.mulVec x.val) -
        (d:ℝ)/2 * K.trace) * x.val i * x.val j =
      ((d:ℝ)*(d+2)/2) * (dotProduct x.val (K.mulVec x.val) * x.val i * x.val j) -
        ((d:ℝ)/2 * K.trace) * (x.val i*x.val j) := by ring
  simp_rw [he]
  have hc : Continuous (fun x : Direction d => dotProduct x.val (K.mulVec x.val)) := by
    simp only [mulVec,dotProduct]
    fun_prop
  rw [integral_sub (sphere_integrable (by fun_prop)) (sphere_integrable (by fun_prop)),
    integral_const_mul,integral_const_mul,quadratic_mean,coord_cov,hh]
  split <;> field_simp <;> ring

end CausalEraseGatesRaiseLinearAttentionRecall
