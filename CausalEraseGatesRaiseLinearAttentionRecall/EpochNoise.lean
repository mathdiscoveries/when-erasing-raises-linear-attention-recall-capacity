/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.EpochPairNoise
public import CausalEraseGatesRaiseLinearAttentionRecall.EpochDirections
public import CausalEraseGatesRaiseLinearAttentionRecall.EpochNormNoise

/-!
# Five simultaneous tests for a write epoch
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d m : ℕ} [NeZero r] [NeZero d] (J : Finset (Fin m))
  (G : Sample r d m → Matrix (Fin r) (Fin d) ℝ)
  (hm : Measurable G) (hf : ∀ x y, (∀ i, i ∉ J → x i = y i) → G x = G y)
  {c T R B p a : ℝ}
local notation "Ω" => Direction d × Direction r
local notation "μ" => (Measure.prod (spherical d) (spherical r))
local notation "W" => (fun x (z : Ω) => c - (r:ℝ)*d/T *
  (WithLp.ofLp (Subtype.val (Prod.snd z)) ⬝ᵥ (G x *ᵥ WithLp.ofLp (Subtype.val (Prod.fst z)))))
local notation "Y" => (fun x (z : Ω) => W x z • vecMulVec
  (WithLp.ofLp (Subtype.val (Prod.snd z))) (WithLp.ofLp (Subtype.val (Prod.fst z))))
local notation "N" => (fun (I : Finset (Fin m)) (x : Sample r d m) =>
  (∑ i ∈ I, Y x (x i)) + ((Finset.card I:ℝ)/T) • G x)
local notation "K" => (fun (x : Sample r d m) i => Prod.fst (x i))
local notation "V" => (fun (x : Sample r d m) i => Prod.snd (x i))

include hm hf in
/-- A single error bound for the five tests of the write epoch. The
query and value directions may themselves come from the epoch. -/
theorem epoch_noise (hb : ∀ x z, |W x z| ≤ B) (hr : 0 ≤ R)
    (ht : ∀ x, (μ).real {z | R < |W x z|} ≤ p) (hp : 0 ≤ p) (ha : 0 < a)
    (hB : 0 ≤ B) {b e f g A L : ℝ} (hb' : 0 < b) (he : 0 < e) (hf' : 0 < f) (hg : 0 < g)
    (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hu : R ≤ a/4) (hv : J.card * R^2 + J.card * (p * B^2) ≤ (a/4)^2)
    (h1 : R ≤ b/128) (h2 : J.card * (R^2/r) ≤ b^2/48)
    (h3 : J.card * (R^2/d) ≤ b^2/48)
    (h4 : R*A ≤ e/4) (h5 : J.card * (R*A)^2 +
      J.card * ((p+2*exp (-(d:ℝ)*A^2/2)) * B^2) ≤ (e/4)^2)
    (h6 : R*L ≤ f/4) (h7 : J.card * (R*L)^2 +
      J.card * ((p+2*exp (-(r:ℝ)*L^2/2)) * B^2) ≤ (f/4)^2)
    (h8 : R*A*L ≤ g/4) (h9 : J.card * (R*A*L)^2 +
      J.card * ((p+(2*exp (-(d:ℝ)*A^2/2)+2*exp (-(r:ℝ)*L^2/2))) * B^2) ≤ (g/4)^2)
    (s : ℝ) :
    let P := fun q : ℝ => (exp (1-s) + J.card*q) * exp (5/16)
    let U := 2*exp (-(d:ℝ)*A^2/2)
    let Z := 2*exp (-(r:ℝ)*L^2/2)
    (sampleLaw r d m).real {x | ¬ (
      (√(((N J x)ᵀ * N J x).trace) < a*s ∧ ‖N J x‖ < b*s + J.card * (p*B)) ∧
      (∀ i, ‖(N (J.erase i) x).toEuclideanLin (K x i).val‖ < e*s) ∧
      (∀ j, ‖((N (J.erase j) x)ᵀ).toEuclideanLin (V x j).val‖ < f*s) ∧
      ∀ i j, |⟪(V x j).val,(N ((J.erase i).erase j) x).toEuclideanLin (K x i).val⟫_ℝ| < g*s)} ≤
      (P p + (4 * (r + d : ℝ) * exp (-s) + J.card*p)) +
      (m*P (p+U) + (m*P (p+Z) + m*(m*P (p+(U+Z))))) := by
  let _ := sampleLaw_probability r d m
  exact failure_pair (epoch_norm_noise J G hm hf hb hr ht hp ha hB hb' hu hv h1 h2 h3 s)
    (failure_pair (epoch_apply J G hm hf hb hr ht hp he hA h4 h5 s)
      (failure_pair (epoch_transpose J G hm hf hb hr ht hp hf' hL h6 h7 s)
        (epoch_pair_noise J G hm hf hb hr ht hp hg hA hL h8 h9 s)))
end CausalEraseGatesRaiseLinearAttentionRecall
