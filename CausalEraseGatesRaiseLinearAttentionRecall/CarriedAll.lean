/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.CarriedFinite
public import CausalEraseGatesRaiseLinearAttentionRecall.CarriedMeasurable

/-!
# Uniform noise estimates for the new values in one erase epoch
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace Matrix.Norms.L2Operator
variable {r d m : ℕ} (J : Finset (Fin m))
    (k : Sample r d m → J → EuclideanSpace ℝ (Fin d))
    (hm : ∀ t, Measurable fun z => k z t)
local notation "K" => (fun (z : Sample r d m) i => Prod.fst (z i))
local notation "V" => (fun (z : Sample r d m) i => Prod.snd (z i))
local notation "W" => (fun z : Sample r d m =>
  ∑ t : J, vecMulVec (WithLp.ofLp (Subtype.val (V z (Subtype.val t)))) (WithLp.ofLp (k z t)))

variable [NeZero r] [NeZero d] {a b e f R A : ℝ}
include hm in
set_option maxHeartbeats 650000 in
/-- Simultaneous carried-write tests on the original sample. The event
requires coherence only between the tested key and other carried keys. -/
theorem carried_all
    (hfix : ∀ z z' : Sample r d m, (∀ i, (z' i).1 = (z i).1) →
      (∀ i ∉ J, (z' i).2 = (z i).2) → k z' = k z)
    (hk : ∀ z t, ‖k z t‖ ≤ 1)
    (hA : 0 ≤ A) (hR : 0 ≤ R)
    (ha : 0 < a) (hb' : 0 < b) (he' : 0 < e) (hf : 0 < f)
    (h1 : 1 ≤ a/4) (h2 : (Fintype.card J : ℝ) ≤ (a/4)^2)
    (h3 : R ≤ b/4)
    (h4 : Fintype.card J * R^2 + Fintype.card J * (2*exp (-(r:ℝ)*R^2/2)) ≤ (b/4)^2)
    (h5 : A ≤ e/4) (h6 : Fintype.card J * A^2 ≤ (e/4)^2)
    (h7 : R*A ≤ f/4)
    (h8 : Fintype.card J * (R*A)^2 +
      Fintype.card J * (2*exp (-(r:ℝ)*R^2/2)*A^2) ≤ (f/4)^2) (s : ℝ) :
    let c := fun z i (t : J) => if t.val = i then ⟪(K z i).val,k z t⟫_ℝ else 0
    let U := fun z i => (W z).toEuclideanLin (K z i).val -
        ∑ t : J, c z i t • (V z t.val).val
    let p₀ := exp (1-s) * exp (5/16)
    let p₁ := (exp (1-s) + Fintype.card J * (2*exp (-(r:ℝ)*R^2/2))) * exp (5/16)
    (sampleLaw r d m).real {z | ¬ ∀ i j : Fin m,
      (∀ t : J, t.val ≠ i → |⟪(K z i).val,k z t⟫_ℝ| ≤ A) →
      √(((W z)ᵀ * W z).trace) < a*s ∧
      ‖((W z)ᵀ).toEuclideanLin (V z j).val‖ < b*s + 2 ∧
      ‖U z i‖ < e*s ∧ |⟪(V z j).val,U z i⟫_ℝ| < f*s + 2*A} ≤
        m*(m*(p₀ + (p₁ + (p₀ + p₁)))) := by
  let _ := spherical_probability r
  let _ := sampleLaw_probability r d m
  intro c U p₀ p₁
  have hp : 0 ≤ p₀ + (p₁ + (p₀ + p₁)) := by unfold p₀ p₁; positivity
  refine failure_all fun i => failure_all fun j => ?_
  simp only [not_imp]
  refine repair_section J (carried_event J k hm i j A a b e f s) hp ?_
  intro z
  let w : (J → Direction r) → Sample r d m :=
    fun x i => (K z i, if hi : i ∈ J then x ⟨i,hi⟩ else V z i)
  have he (x) : k (w x) = k z := hfix z (w x) (fun _ => rfl) (fun i hi => by simp [w,hi])
  have hb (x) (t : J) : V (w x) t.val = x t := by simp [w,t.property]
  have hv : (∃ v, ∀ x, V (w x) j = v) ∨ (∃ t : J, ∀ x, V (w x) j = x t) := by
    by_cases hj : j ∈ J
    · exact Or.inr ⟨⟨j,hj⟩,fun x => hb x ⟨j,hj⟩⟩
    exact Or.inl ⟨V z j,fun x => by simp [w,hj]⟩
  by_cases h : ∀ t : J, t.val ≠ i → |⟪(K z i).val,k z t⟫_ℝ| ≤ A
  · have hc (t) : |⟪(K z i).val,k z t⟫_ℝ - c z i t| ≤ A := by
      by_cases ht : t.val = i
      · simpa [c,ht] using hA
      simpa [c,ht] using h t ht
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
      (carried_finite (k z) (hk z) _ hv _ _ hc hA hR ha hb' he' hf h1 h2 h3 h4 h5 h6 h7 h8 s)
    intro x hx
    have hh := hx.2
    have hw : W (w x) = ∑ t : J, vecMulVec (x t).val (k z t).ofLp := by
      simp only [he,hb]
    have hu : U (w x) i = (∑ t : J, vecMulVec (x t).val (k z t).ofLp).toEuclideanLin
        (K z i).val - ∑ t, c z i t • (x t).val := by
      unfold U
      rw [hw]
      simp only [c,he,hb]
      rfl
    change ¬ (√(((W (w x))ᵀ * W (w x)).trace) < a*s ∧
      ‖((W (w x))ᵀ).toEuclideanLin (V (w x) j).val‖ < b*s + 2 ∧
      ‖U (w x) i‖ < e*s ∧ |⟪(V (w x) j).val,U (w x) i⟫_ℝ| < f*s + 2*A) at hh
    rw [hw,hu] at hh
    exact hh
  refine (measureReal_mono (s₂ := ∅) ?_ (measure_ne_top _ _)).trans (measureReal_empty.le.trans hp)
  intro x hx
  apply h
  rw [← he x]
  exact hx.1
end CausalEraseGatesRaiseLinearAttentionRecall
