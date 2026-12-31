/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Recurrence

/-!
# Second and fourth coordinate tensors of the uniform sphere
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
variable {q : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin q)

/-- In the fourth moment expansion, an unpaired index gives zero by reflection. -/
theorem fourth_singleton {a b c e : Fin q} (hb : a ≠ b) (hc : a ≠ c) (he : a ≠ e) :
    (∫ x : Direction q, x.val a*x.val b*x.val c*x.val e ∂spherical q) = 0 := by
  let u (k : Fin q) := EuclideanSpace.single k (1:ℝ)
  let U := Submodule.reflection (ℝ ∙ u a)ᗮ
  have ha : U (-(u a)) = u a := by
    rw [map_neg, show U (u a) = -(u a) from
      Submodule.reflection_orthogonalComplement_singleton_eq_neg _,neg_neg]
  have h (i : Fin q) (hi : a ≠ i) : U (u i) = u i :=
    Submodule.reflection_mem_subspace_eq_self
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        (by simp [u,EuclideanSpace.inner_single_left,hi]))
  have f (x : V) : U x a = -x a := by
    have ht := U.inner_map_map (-(u a)) x
    rw [ha] at ht
    simpa [inner_neg_left,EuclideanSpace.inner_single_left,u] using ht
  have g (i : Fin q) (hi : a ≠ i) (x : V) : U x i = x i := by
    have ht := U.inner_map_map (u i) x
    rw [h i hi] at ht
    simpa [u,EuclideanSpace.inner_single_left] using ht
  have ht := integral_rotate U (fun x => x a*x b*x c*x e) (by fun_prop)
  simp_rw [f,g b hb,g c hc,g e he,neg_mul,integral_neg] at ht
  linarith

variable [NeZero q]

theorem coord_cov (a b : Fin q) :
    (∫ x : Direction q, x.val a*x.val b ∂spherical q) = if a = b then 1/(q:ℝ) else 0 := by
  let u (k : Fin q) := EuclideanSpace.single k (1:ℝ)
  by_cases h : a = b
  · subst b
    let v : Direction q := ⟨u a,mem_sphere_zero_iff_norm.mpr
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin q) |>.1 a)⟩
    simpa [v,u,EuclideanSpace.inner_single_left,sq] using second_moment v
  have hu : ⟪u a,u b⟫_ℝ = 0 := by simp [u,EuclideanSpace.inner_single_left,h]
  simpa [u,EuclideanSpace.inner_single_left,h] using orthogonal_odd _ _ hu 0

theorem fourth_paired (a b : Fin q) :
    (∫ x : Direction q, x.val a^2*x.val b^2 ∂spherical q) =
      (if a = b then 3 else 1) / ((q:ℝ)*(q+2)) := by
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have h := coordinate_recurrence a 1
  norm_num at h
  have h2 : (∫ x : Direction q, x.val a^2 ∂spherical q) = 1/(q:ℝ) := by
    simpa [sq] using coord_cov a a
  rw [h2] at h
  have h4 : (∫ x : Direction q, x.val a^4 ∂spherical q) = 3/((q:ℝ)*(q+2)) := by
    apply mul_left_cancel₀ (show (q:ℝ)+2 ≠ 0 by positivity)
    rw [h]
    field_simp
  by_cases hab : a = b
  · subst b
    simp only [↓reduceIte, ← pow_add]
    exact h4
  simp only [hab,↓reduceIte]
  have hm := mixed_moment hab 1
  norm_num at hm
  rw [h4] at hm
  rw [div_eq_mul_inv] at hm ⊢
  linarith

theorem fourth_two (a b c : Fin q) :
    (∫ x : Direction q, x.val a*x.val a*x.val b*x.val c ∂spherical q) =
      (if b = c then (if a = b then 3 else 1) / ((q:ℝ)*(q+2)) else 0) := by
  by_cases hb : b = c
  · subst c
    simpa [sq,mul_assoc] using fourth_paired a b
  simp only [hb,↓reduceIte]
  by_cases hab : a = b
  · subst b
    convert! fourth_singleton (Ne.symm hb) (Ne.symm hb) (Ne.symm hb) using 1
    apply integral_congr_ae
    filter_upwards with x
    ring
  convert! fourth_singleton (Ne.symm hab) (Ne.symm hab) hb using 1
  apply integral_congr_ae
  filter_upwards with x
  ring

/-- Section 1.4. Each of the three contractions contributes once. -/
theorem fourth_tensor (a b c e : Fin q) :
    (∫ x : Direction q, x.val a*x.val b*x.val c*x.val e ∂spherical q) =
      ((if a = b ∧ c = e then 1 else 0) +
       (if a = c ∧ b = e then 1 else 0) +
       (if a = e ∧ b = c then 1 else 0)) / ((q:ℝ)*(q+2)) := by
  by_cases hab : a = b
  · subst b
    rw [fourth_two]
    split_ifs <;> first | (exfalso; grind) | norm_num
  by_cases hac : a = c
  · subst c
    simp only [show ∀ x : V, x a*x b*x a*x e = x a*x a*x b*x e by intro x; ring]
    rw [fourth_two]
    split_ifs <;> first | (exfalso; grind) | norm_num
  by_cases hae : a = e
  · subst e
    simp only [show ∀ x : V, x a*x b*x c*x a = x a*x a*x b*x c by intro x; ring]
    rw [fourth_two]
    split_ifs <;> first | (exfalso; grind) | norm_num
  simp [fourth_singleton hab hac hae,hab,hac,hae]

end CausalEraseGatesRaiseLinearAttentionRecall
