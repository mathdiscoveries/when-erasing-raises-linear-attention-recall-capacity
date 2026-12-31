/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.BatchGate
public import CausalEraseGatesRaiseLinearAttentionRecall.EraseNoiseFinite

/-!
# Fresh-value estimates for the clipped quadratic gate
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d m : ℕ} {J : Finset (Fin m)} {l : List (Fin m)}
    (D : Sample r d m → Matrix (Fin d) (Fin d) ℝ)
    (hd : Measurable D)
    (hd' : ∀ x y, (∀ t ∉ J, x t = y t) → D x = D y)
    (hl : l.Nodup) (hj : l.toFinset = J)
local notation "K" => (fun (x : Sample r d m) i => Prod.fst (x i))
local notation "F" => (fun (x : Sample r d m) i => (d:ℝ)*(d+2)/2*
  (WithLp.ofLp (Subtype.val (K x i)) ⬝ᵥ (D x *ᵥ WithLp.ofLp (Subtype.val (K x i)))) - (d:ℝ)/2*Matrix.trace (D x))
local notation "b" => (fun x i => ite (F x i ∈ Set.Icc (0:ℝ) 1) (F x i) 0)
local notation "X" => (fun x i => (1 : Matrix (Fin d) (Fin d) ℝ) - b x i • vecMulVec (WithLp.ofLp (Subtype.val (K x i))) (WithLp.ofLp (Subtype.val (K x i))))
local notation "P" => (fun x (p : List (Fin m)) => List.prod (List.map (X x) p))
local notation "L" => (fun (i : J) => List.take (List.idxOf (Subtype.val i) l) l)
local notation "R" => (fun (i : J) => List.drop (List.idxOf (Subtype.val i) l + 1) l)

local notation "V" => (fun (z : Sample r d m) i => Prod.snd (z i))

variable [NeZero d] [NeZero r] {a c e f Z A B : ℝ}
include hd hd' hl hj in
set_option maxHeartbeats 600000 in
/-- The batch noise bounds with the actual clipped erase products,
before multiplying by the write strength of four. -/
theorem batch_noise (hB : 0 ≤ B) (H : ℝ)
    (hA : 0 ≤ A) (hR : 0 ≤ Z)
    (ha : 0 < a) (hb' : 0 < c) (he' : 0 < e) (hf : 0 < f)
    (h1 : 1 ≤ a/4) (h2 : (Fintype.card J : ℝ) ≤ (a/4)^2)
    (h3 : Z ≤ c/4)
    (h4 : Fintype.card J * Z^2 + Fintype.card J * (2*exp (-(r:ℝ)*Z^2/2)) ≤ (c/4)^2)
    (h5 : A ≤ e/4) (h6 : Fintype.card J * A^2 ≤ (e/4)^2)
    (h7 : Z*A ≤ f/4)
    (h8 : Fintype.card J * (Z*A)^2 +
      Fintype.card J * (2*exp (-(r:ℝ)*Z^2/2)*A^2) ≤ (f/4)^2) (s : ℝ)  :
    let E := √(B*H)
    let k := fun z (t : J) => ((P z (R t))ᵀ).toEuclideanLin (K z t.val).val
    let W := fun z => ∑ t : J, vecMulVec (V z t.val).val (k z t).ofLp
    let U := fun z i => (W z).toEuclideanLin (K z i).val -
        (if i ∈ J then (V z i).val else 0)
    let p₀ := exp (1-s) * exp (5/16)
    let p₁ := (exp (1-s) + Fintype.card J * (2*exp (-(r:ℝ)*Z^2/2))) * exp (5/16)
    (sampleLaw r d m).real {z | ¬ ((∀ t ∈ J, b z t ≤ B) →
      ‖∑ t ∈ J, vecMulVec (K z t).val (K z t).val‖ ≤ H → ∀ i j : Fin m,
      √(((W z)ᵀ * W z).trace) < a*s ∧
      ‖((W z)ᵀ).toEuclideanLin (V z j).val‖ < c*s + 2 ∧
      ‖U z i‖ < e*s + E ∧ |⟪(V z j).val,U z i⟫_ℝ| < f*s + 2*A + E)} ≤
      m*(Fintype.card J*(2*exp (-(d:ℝ)*A^2/2))) + m*(m*(p₀ + (p₁ + (p₀ + p₁)))) := by
  let _ := sampleLaw_probability r d m
  intro E k W U p₀ p₁
  have hp (x) (t : J) : ‖P x (R t)‖ ≤ 1 :=
    product_contraction (K x) (b x) (R t) (fun i _ => erase_clipped D x i)
  have hv (z z' : Sample r d m) (h : ∀ i, (z' i).1 = (z i).1)
      (h' : ∀ i ∉ J, (z' i).2 = (z i).2) :
      (fun t => P z' (R t)) = (fun t => P z (R t)) := by
    funext t
    exact subproduct_fixed D hd' (R t) z' z
      (fun i hi => Prod.ext (h i) (h' i hi)) (fun i _ => h i)
  have ht := erase_noise_finite J (fun x t => P x (R t))
    (fun t => subproduct_measurable D hd (R t)) hp
    (fun t x y h _ => (split_fixed D hd' hl hj t x y h).2)
    hv hA hR ha hb' he' hf h1 h2 h3 h4 h5 h6 h7 h8 s (Real.sqrt_nonneg (B*H))
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ht
  intro x hx h
  exact hx (fun hu hc => h (fun i => (split_norms D hl hj x i hB hu hc).2.2.2))
end CausalEraseGatesRaiseLinearAttentionRecall
