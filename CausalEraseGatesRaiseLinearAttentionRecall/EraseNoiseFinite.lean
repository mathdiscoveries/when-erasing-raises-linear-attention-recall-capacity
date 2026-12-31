/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.CarriedDiagonal

/-!
# Column and score tests with the unmodified fresh value as signal
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace Matrix.Norms.L2Operator
variable {r d m : ℕ} (J : Finset (Fin m))
    (P : Sample r d m → J → Matrix (Fin d) (Fin d) ℝ)
    [NeZero r] [NeZero d] {a b e f R A : ℝ}
local notation "K" => (fun (z : Sample r d m) i => Prod.fst (z i))
local notation "V" => (fun (z : Sample r d m) i => Prod.snd (z i))

set_option maxHeartbeats 600000 in
/-- The four simultaneous tests on the fresh noise, subtracting the
original values under a uniform bound on the subproduct displacements. -/
theorem erase_noise_finite
    (hm : ∀ t, Measurable fun x => P x t)
    (hp : ∀ x t, ‖P x t‖ ≤ 1)
    (hkey : ∀ (t : J) x y, (∀ i, i ≠ t.val → x i = y i) → (x t.val).2 = (y t.val).2 →
      P x t = P y t)
    (hval : ∀ z z' : Sample r d m, (∀ i, (z' i).1 = (z i).1) →
      (∀ i ∉ J, (z' i).2 = (z i).2) → P z' = P z)
    (hA : 0 ≤ A) (hR : 0 ≤ R)
    (ha : 0 < a) (hb' : 0 < b) (he' : 0 < e) (hf : 0 < f)
    (h1 : 1 ≤ a/4) (h2 : (Fintype.card J : ℝ) ≤ (a/4)^2)
    (h3 : R ≤ b/4)
    (h4 : Fintype.card J * R^2 + Fintype.card J * (2*exp (-(r:ℝ)*R^2/2)) ≤ (b/4)^2)
    (h5 : A ≤ e/4) (h6 : Fintype.card J * A^2 ≤ (e/4)^2)
    (h7 : R*A ≤ f/4)
    (h8 : Fintype.card J * (R*A)^2 +
      Fintype.card J * (2*exp (-(r:ℝ)*R^2/2)*A^2) ≤ (f/4)^2) (s : ℝ) {E : ℝ} (hE : 0 ≤ E) :
    let k := fun z (t : J) => ((P z t)ᵀ).toEuclideanLin (K z t.val).val
    let W := fun z => ∑ t : J, vecMulVec (V z t.val).val (k z t).ofLp
    let U := fun z i => (W z).toEuclideanLin (K z i).val -
        (if i ∈ J then (V z i).val else 0)
    let p₀ := exp (1-s) * exp (5/16)
    let p₁ := (exp (1-s) + Fintype.card J * (2*exp (-(r:ℝ)*R^2/2))) * exp (5/16)
    (sampleLaw r d m).real {z | ¬ ((∀ t, ‖P z t - 1‖ ≤ E) → ∀ i j : Fin m,
      √(((W z)ᵀ * W z).trace) < a*s ∧
      ‖((W z)ᵀ).toEuclideanLin (V z j).val‖ < b*s + 2 ∧
      ‖U z i‖ < e*s + E ∧ |⟪(V z j).val,U z i⟫_ℝ| < f*s + 2*A + E)} ≤
      m*(Fintype.card J*(2*exp (-(d:ℝ)*A^2/2))) + m*(m*(p₀ + (p₁ + (p₀ + p₁)))) := by
  let _ := sampleLaw_probability r d m
  intro k W U p₀ p₁
  have ht := erase_noise J P hm hp hkey hval hA hR ha hb' he' hf h1 h2 h3 h4 h5 h6 h7 h8 s
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ht
  intro z hz h
  apply hz
  intro hP i j
  let D := ∑ t : J, (if t.val = i then ⟪(K z i).val,k z t⟫_ℝ else 0) • (V z t.val).val
  let Y := (W z).toEuclideanLin (K z i).val
  let X := if i ∈ J then (V z i).val else 0
  have hd : ‖D-X‖ ≤ E := diagonal_replacement J i z (P z) hE hP
  have h' := h i j
  refine ⟨h'.1,h'.2.1,?_,?_⟩
  · change ‖Y-X‖ < _
    rw [show Y-X = Y-D+(D-X) by abel]
    exact (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le h'.2.2.1 hd)
  · change |⟪(V z j).val,Y-X⟫_ℝ| < _
    rw [show Y-X = Y-D+(D-X) by abel,inner_add_right]
    refine (abs_add_le _ _).trans_lt (add_lt_add_of_lt_of_le h'.2.2.2
      ((abs_real_inner_le_norm _ _).trans ?_))
    rwa [mem_sphere_zero_iff_norm.mp (V z j).property,one_mul]
end CausalEraseGatesRaiseLinearAttentionRecall
