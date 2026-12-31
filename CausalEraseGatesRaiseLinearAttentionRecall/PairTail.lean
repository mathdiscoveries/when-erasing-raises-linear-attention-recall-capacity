/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Interference
public import CausalEraseGatesRaiseLinearAttentionRecall.Resample

/-!
# Bounds for two sampled directions and the residual noise
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
variable {q r d m : ℕ} [NeZero q] [NeZero r] [NeZero d]

theorem abs_cap (u : Direction q) {a : ℝ} (ha : 0 ≤ a) :
    (spherical q).real {x | a ≤ |⟪u.val,x.val⟫_ℝ|} ≤ 2 * Real.exp (-(q:ℝ)*a^2/2) := by
  let _ := spherical_probability q
  let v : Direction q := ⟨-u.val, mem_sphere_zero_iff_norm.mpr
    ((norm_neg _).trans (mem_sphere_zero_iff_norm.mp u.property))⟩
  rw [two_mul]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    (add_le_add (cap_upper u ha) (cap_upper v ha)))
  intro x hx
  simpa only [Set.mem_union, Set.mem_ofPred_eq, v, inner_neg_left, le_abs] using hx

/-- Apply the cap estimate to the second item with the first held fixed. -/
theorem pair_cap (F : Direction d × Direction r → Direction q)
    (hF : MeasurePreserving F ((spherical d).prod (spherical r)) (spherical q))
    {i j : Fin m} (hij : i ≠ j) {a : ℝ} (ha : 0 ≤ a) :
    (sampleLaw r d m).real {ω | a ≤ |⟪(F (ω i)).val,(F (ω j)).val⟫_ℝ|} ≤
      2 * Real.exp (-(q:ℝ)*a^2/2) := by
  let _ := spherical_probability r
  let _ := spherical_probability d
  let μ := (spherical d).prod (spherical r)
  refine section_bound μ {i} (measurableSet_le measurable_const ?_) (by positivity) ?_
  · have := hF.measurable
    fun_prop
  intro z
  simp only [Set.mem_ofPred_eq, Finset.mem_singleton, ↓reduceIte, hij.symm]
  let f : Sample r d m → Direction q := fun x => F (x j)
  have hf : MeasurePreserving f (sampleLaw r d m) (spherical q) :=
    hF.comp (measurePreserving_eval (fun _ => μ) j)
  let E : Set (Direction q) := {x | a ≤ |⟪(F (z i)).val,x.val⟫_ℝ|}
  have hE : MeasurableSet E := measurableSet_le measurable_const (by fun_prop)
  change (sampleLaw r d m).real (f ⁻¹' E) ≤ _
  rw [measureReal_def, hf.measure_preimage hE.nullMeasurableSet]
  exact abs_cap _ ha

theorem residual_bound (y : EuclideanSpace ℝ (Fin r)) (u : Direction d)
    (s : Finset (Fin m)) {L Q : ℝ} (hL : 0 < L) (hQ : Q = (r:ℝ)*d)
    (hθ : 26 * L^2 / Q ≤ 1/100) (hy : ‖y‖^2 ≤ 2.02)
    (hm : (s.card : ℝ) ≤ Q / (10*L)) :
    (sampleLaw r d m).real {ω | (∑ i ∈ s,
      ⟪y,(ω i).2.val⟫_ℝ * ⟪u.val,(ω i).1.val⟫_ℝ) ≤ -0.98} ≤ Real.exp (-2.1*L) := by
  let _ := sampleLaw_probability r d m
  let θ := 26 * L^2 / Q
  have hr : 0 < (r:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne r))
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hq : 0 < Q := hQ.symm ▸ mul_pos hr hd
  have hθ₀ : 0 ≤ θ := by unfold θ; positivity
  change θ ≤ _ at hθ
  have he : ((-5*L)*‖y‖)^2 / (2*(r:ℝ)) ≤ θ*d := by
    unfold θ
    rw [hQ,mul_pow,mul_pow]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hy (sq_nonneg L)]
  let f (ω : Sample r d m) := Real.exp ((-5*L)*∑ i ∈ s,
      ⟪y,(ω i).2.val⟫_ℝ * ⟪u.val,(ω i).1.val⟫_ℝ)
  have hf : Integrable f (sampleLaw r d m) :=
    (show Continuous f by unfold f; fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hh := mul_meas_ge_le_integral_of_nonneg (f := f)
    (.of_forall fun _ => (Real.exp_pos _).le) hf (Real.exp (4.9*L))
  apply le_of_mul_le_mul_left _ (Real.exp_pos (4.9*L))
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (Real.exp_pos _).le)
    (hh.trans ((noise_mgf y u _ hθ₀ (by linarith) he s).trans ?_))
  · intro ω h
    exact Real.exp_le_exp.mpr (by
      rw [show 4.9*L = (-5*L)*(-0.98) by ring]
      exact mul_le_mul_of_nonpos_left h (by linarith))
  have hz : 0 < 1-2*θ := by linarith
  have hlog : Real.log (1 / √(1-2*θ)) ≤ 1.05*θ := by
    rw [one_div, Real.log_inv, Real.log_sqrt hz.le]
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hz)
    rw [Real.log_inv] at h
    have h' : (1-2*θ)⁻¹ ≤ 2.1*θ+1 := by
      rw [inv_le_iff_one_le_mul₀ hz]
      nlinarith [mul_le_mul_of_nonneg_left hθ hθ₀]
    linarith
  rw [← Real.exp_log (show 0 < 1 / √(1-2*θ) by positivity), ← Real.exp_nat_mul,
    ← Real.exp_add, Real.exp_le_exp]
  refine (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)).trans
    ((mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 1.05*θ)).trans ?_)
  unfold θ
  field_simp
  nlinarith

end CausalEraseGatesRaiseLinearAttentionRecall
