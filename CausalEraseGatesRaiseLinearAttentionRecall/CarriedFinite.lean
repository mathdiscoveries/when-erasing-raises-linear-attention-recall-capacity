/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.CarriedFrobenius
public import CausalEraseGatesRaiseLinearAttentionRecall.CarriedTests
public import CausalEraseGatesRaiseLinearAttentionRecall.CarriedProjection
public import CausalEraseGatesRaiseLinearAttentionRecall.BatchAll

/-!
# Four finite estimates for propagated writes
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {r d : ℕ} [NeZero r] {a b e f R A : ℝ}

set_option maxHeartbeats 500000 in
/-- Simultaneous noise tests for the unscaled fresh sum in an erase epoch.
The pole for the row and score may be a fresh value. The column and score
errors exclude the prescribed coefficients c. -/
theorem carried_finite (k : ι → EuclideanSpace ℝ (Fin d)) (hk : ∀ i, ‖k i‖ ≤ 1)
    (y : (ι → Direction r) → Direction r)
    (hy : (∃ v, ∀ x, y x = v) ∨ (∃ i, ∀ x, y x = x i))
    (z : Direction d) (c : ι → ℝ) (hc : ∀ i, |⟪z.val,k i⟫_ℝ - c i| ≤ A)
    (hA : 0 ≤ A) (hR : 0 ≤ R)
    (ha : 0 < a) (hb : 0 < b) (he : 0 < e) (hf : 0 < f)
    (h1 : 1 ≤ a/4) (h2 : (Fintype.card ι : ℝ) ≤ (a/4)^2)
    (h3 : R ≤ b/4)
    (h4 : Fintype.card ι * R^2 + Fintype.card ι * (2*exp (-(r:ℝ)*R^2/2)) ≤ (b/4)^2)
    (h5 : A ≤ e/4) (h6 : Fintype.card ι * A^2 ≤ (e/4)^2)
    (h7 : R*A ≤ f/4)
    (h8 : Fintype.card ι * (R*A)^2 +
      Fintype.card ι * (2*exp (-(r:ℝ)*R^2/2)*A^2) ≤ (f/4)^2) (s : ℝ) :
    let W := fun x : ι → Direction r => ∑ i, vecMulVec (x i).val (k i).ofLp
    let U := fun x => (W x).toEuclideanLin z.val - ∑ i, c i • (x i).val
    let p₀ := exp (1-s) * exp (5/16)
    let p₁ := (exp (1-s) + Fintype.card ι * (2*exp (-(r:ℝ)*R^2/2))) * exp (5/16)
    (Measure.pi fun _ : ι => spherical r).real {x | ¬ (
      √(((W x)ᵀ*W x).trace) < a*s ∧
      ‖((W x)ᵀ).toEuclideanLin (y x).val‖ < b*s + 2 ∧
      ‖U x‖ < e*s ∧ |⟪(y x).val,U x⟫_ℝ| < f*s + 2*A)} ≤
      p₀ + (p₁ + (p₀ + p₁)) := by
  let _ := spherical_probability r
  intro W U p₀ p₁
  refine failure_pair ?_ (failure_pair ?_ (failure_pair ?_ ?_))
  · simp only [not_lt]
    exact carried_frobenius k hk ha h1 (by simpa using h2) s
  · simp only [not_lt,W,carried_row]
    simpa only [mul_one] using carried_projection k hk y hy zero_le_one hR hb
      (by simpa using h3) (by simpa using h4) s
  · simp only [not_lt,U,W,carried_column]
    exact carried_vector z _ hc he h5 h6 s
  · simp only [not_lt,U,W,carried_score]
    have h (i) : ‖⟪z.val,k i⟫_ℝ - c i‖ ≤ A := by rw [Real.norm_eq_abs]; exact hc i
    simpa only [Real.norm_eq_abs] using carried_projection _ h y hy hA hR hf h7 h8 s
end CausalEraseGatesRaiseLinearAttentionRecall
