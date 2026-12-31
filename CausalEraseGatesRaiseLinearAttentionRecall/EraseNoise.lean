/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.ProductContraction

/-!
# Simultaneous readouts for new writes in an erase epoch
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
/-- Noise from the fresh values, before scaling by four. The signal
left out of the column and score tests retains its exact diagonal multiplier. -/
theorem erase_noise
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
      Fintype.card J * (2*exp (-(r:ℝ)*R^2/2)*A^2) ≤ (f/4)^2) (s : ℝ) :
    let k := fun z (t : J) => ((P z t)ᵀ).toEuclideanLin (K z t.val).val
    let W := fun z => ∑ t : J, vecMulVec (V z t.val).val (k z t).ofLp
    let c := fun z i (t : J) => if t.val = i then ⟪(K z i).val,k z t⟫_ℝ else 0
    let U := fun z i => (W z).toEuclideanLin (K z i).val -
        ∑ t : J, c z i t • (V z t.val).val
    let p₀ := exp (1-s) * exp (5/16)
    let p₁ := (exp (1-s) + Fintype.card J * (2*exp (-(r:ℝ)*R^2/2))) * exp (5/16)
    (sampleLaw r d m).real {z | ¬ ∀ i j : Fin m,
      √(((W z)ᵀ * W z).trace) < a*s ∧
      ‖((W z)ᵀ).toEuclideanLin (V z j).val‖ < b*s + 2 ∧
      ‖U z i‖ < e*s ∧ |⟪(V z j).val,U z i⟫_ℝ| < f*s + 2*A} ≤
      m*(Fintype.card J*(2*exp (-(d:ℝ)*A^2/2))) + m*(m*(p₀ + (p₁ + (p₀ + p₁)))) := by
  let _ := sampleLaw_probability r d m
  intro k W c U p₀ p₁
  have hk (x t) : ‖k x t‖ ≤ 1 := contraction_unit _ ((transpose_norm _).trans_le (hp x t)) _
  have hkm (t) : Measurable fun x => k x t := repair_eval_measurable
    (transpose_measurable (hm t)) (show Measurable fun x => K x t.val by fun_prop)
  have hfix (z z' : Sample r d m) (h : ∀ i, (z' i).1 = (z i).1)
      (h' : ∀ i ∉ J, (z' i).2 = (z i).2) : k z' = k z := by
    funext t
    simp only [k,hval z z' h h',h]
  have h₁ := carried_overlap J P hm hkey (fun x t i => contraction_unit _ (hp x t) _) hA
  have h₂ := carried_all J k hkm hfix hk hA hR ha hb' he' hf h1 h2 h3 h4 h5 h6 h7 h8 s
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (failure_pair h₁ h₂)
  intro z hz h
  exact hz fun i j => h.2 i j (h.1 i)
end CausalEraseGatesRaiseLinearAttentionRecall
