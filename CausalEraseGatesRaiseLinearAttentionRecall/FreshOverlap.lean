/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.FreshImage
public import CausalEraseGatesRaiseLinearAttentionRecall.LateImage

/-!
# Off-diagonal overlaps of two test readouts
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
variable {r d m : ℕ} [NeZero r] [NeZero d] {A L : ℝ}

omit [NeZero r] in
theorem image_overlap (B : Matrix (Fin r) (Fin d) ℝ) (k : Direction d)
    (ha : 0 < A) (h : 40*L ≤ (d:ℝ)*A^2) :
    (spherical d).real {z | A * (‖B‖ * √(∑ b, (B *ᵥ k.val) b ^ 2)) <
      |(B *ᵥ k.val) ⬝ᵥ (B *ᵥ z.val)|} ≤ 2 * exp (-(20*L)) := by
  let _ := spherical_probability d
  have he := fresh_key (Bᵀ*B) k ha h
  rw [transpose_mul,transpose_transpose] at he
  simp only [← mulVec_mulVec,dotProduct_transpose_mulVec] at he
  refine (measureReal_mono ?_).trans he
  intro z hz
  have hg := Real.sqrt_le_sqrt (op_energy Bᵀ (B *ᵥ k.val))
  rw [transpose_norm,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)] at hg
  rw [Set.mem_ofPred_eq,dotProduct_comm] at hz
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hg ha.le) hz

/-- The fresh key in the off-diagonal bound of H2 is the second test key. -/
theorem fresh_overlap (i j : Fin m) (hne : i ≠ j)
    (M : Sample r d m → Matrix (Fin r) (Fin d) ℝ) (hm : Continuous M)
    (hf : ∀ x y, (∀ k, k ≠ j → x k = y k) → M x = M y)
    (ha : 0 < A) (h : 40*L ≤ (d:ℝ)*A^2) :
    (sampleLaw r d m).real {x |
      A * (‖M x‖ * √(∑ b, (M x *ᵥ (x i).1.val) b ^ 2)) <
      |(M x *ᵥ (x i).1.val) ⬝ᵥ (M x *ᵥ (x j).1.val)|} ≤ 2 * exp (-(20*L)) := by
  let _ := spherical_probability r
  let _ := spherical_probability d
  let F (x : Sample r d m) := (M x,(x i).1)
  have hh : ∀ x y, (∀ k, k ≠ j → x k = y k) → F x = F y :=
    fun x y e => Prod.ext (hf x y e) (congrArg Prod.fst (e i hne))
  refine fresh_section ((spherical d).prod (spherical r)) j F hh
    (fun u => {z | A * (‖u.1‖ * √(∑ b, (u.1 *ᵥ u.2.val) b ^ 2)) <
      |(u.1 *ᵥ u.2.val) ⬝ᵥ (u.1 *ᵥ z.1.val)|}) ?_ ?_ (by positivity) ?_
  · intro u
    simp only [mulVec,dotProduct]
    exact measurableSet_lt measurable_const (by fun_prop)
  · simp only [F,Set.mem_ofPred_eq,mulVec,dotProduct]
    exact measurableSet_lt (by fun_prop) (by fun_prop)
  intro x
  let B := M x
  let k := (x i).1
  have hp : MeasurePreserving Prod.fst ((spherical d).prod (spherical r)) (spherical d) :=
    measurePreserving_fst
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (hp.measure_preimage_le
    {z | A * (‖B‖ * √(∑ b, (B *ᵥ k.val) b ^ 2)) <
      |(B *ᵥ k.val) ⬝ᵥ (B *ᵥ z.val)|})).trans (image_overlap B k ha h)
end CausalEraseGatesRaiseLinearAttentionRecall
