/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.EpochNoise
public import CausalEraseGatesRaiseLinearAttentionRecall.EpochRange
public import CausalEraseGatesRaiseLinearAttentionRecall.WriteScoreError
public import CausalEraseGatesRaiseLinearAttentionRecall.WriteNormError

/-!
# Write-epoch dynamics with explicit failure probability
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
local notation "W" => (fun x (z : Ω) => c - (r:ℝ)*d/Finset.card J *
  (WithLp.ofLp (Subtype.val (Prod.snd z)) ⬝ᵥ (G x *ᵥ WithLp.ofLp (Subtype.val (Prod.fst z)))))
local notation "Y" => (fun x (z : Ω) => W x z • vecMulVec
  (WithLp.ofLp (Subtype.val (Prod.snd z))) (WithLp.ofLp (Subtype.val (Prod.fst z))))
local notation "N" => (fun (I : Finset (Fin m)) (x : Sample r d m) =>
  (∑ i ∈ I, Y x (x i)) + ((Finset.card I:ℝ)/Finset.card J) • G x)
local notation "K" => (fun (x : Sample r d m) i => Prod.fst (x i))
local notation "V" => (fun (x : Sample r d m) i => Prod.snd (x i))

local notation "S" => (fun (x : Sample r d m) => ∑ t ∈ J, Y x (x t))
local notation "u" => (fun (x : Sample r d m) (i : Fin m) =>
  ite (i ∈ J) (W x (x i)) 0)
set_option maxHeartbeats 500000 in
include hm hf in
/-- Write-epoch increments in Section 3.6. The operator, image,
adjoint and scalar costs of the repair enter separately. -/
theorem write_finite (hJ : 0 < J.card) {Γ t : ℝ} (ht : 0 ≤ t)
    (hΓ : ∀ x, √(((G x)ᵀ*G x).trace) ≤ Γ)
    (hc : c = 4 + t*(√((r:ℝ)*d)*Γ/J.card))
    (hr : 4 + 2*t*(√((r:ℝ)*d)*Γ/J.card) ≤ R)
    (hb : |c| + |(r:ℝ)*d/J.card| * Γ ≤ B)
    (hp : 2 * (√2 * exp (-(t/√2))) ≤ p)
    (hR : 0 ≤ R) (ha : 0 < a)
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
      (∀ i ∈ J, W x (x i) ∈ Set.Icc 4 R) ∧
      (√(((S x)ᵀ * S x).trace) ≤ a*s + Γ ∧ ‖S x‖ ≤ b*s + J.card * (p*B) + ‖G x‖) ∧
      (∀ i, ‖(S x).toEuclideanLin (K x i).val - u x i • (V x i).val‖ ≤
        e*s + ‖(G x).toEuclideanLin (K x i).val‖) ∧
      (∀ j, ‖((S x)ᵀ).toEuclideanLin (V x j).val‖ ≤
        f*s + ‖((G x)ᵀ).toEuclideanLin (V x j).val‖ + R) ∧
      ∀ i j, (∀ k, i ≠ k → |⟪(K x i).val,(K x k).val⟫_ℝ| ≤ A) → ∀ ρ : ℝ,
        |⟪(V x j).val,(S x).toEuclideanLin (K x i).val⟫_ℝ -
          u x i*⟪(V x j).val,(V x i).val⟫_ℝ + ρ| ≤
        g*s + R*A + |⟪(V x j).val,(G x).toEuclideanLin (K x i).val⟫_ℝ - ρ| +
          2/(J.card:ℝ)*|ρ|)} ≤
      J.card*p + ((P p + (4 * (r + d : ℝ) * exp (-s) + J.card*p)) +
      (m*P (p+U) + (m*P (p+Z) + m*(m*P (p+(U+Z)))))) := by
  let _ := sampleLaw_probability r d m
  let _ := spherical_probability r
  let _ := spherical_probability d
  obtain ⟨habs,hout⟩ := epoch_weight_bounds (T := (J.card:ℝ)) G ht (by exact_mod_cast hJ) hΓ hc hr hb hp
  have htail (x) : (μ).real {z | R < |W x z|} ≤ p := by
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (hout x)
    intro z hz h
    exact not_lt.mpr ((abs_of_nonneg (le_trans (by norm_num : (0:ℝ) ≤ 4) h.1)).trans_le h.2) hz
  have hp' : 0 ≤ p := le_trans (by positivity) hp
  have hn := epoch_noise J G hm hf habs hR htail hp' ha hB hb' he hf' hg hA hL
    hu hv h1 h2 h3 h4 h5 h6 h7 h8 h9 s
  dsimp only at hn ⊢
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (failure_pair (epoch_range J G hm hf hp' hout) hn)
  intro x hx h
  apply hx
  obtain ⟨hw,⟨hn₁,hn₂⟩,hc₁,hc₂,hs⟩ := h
  let w := fun i => W x (x i)
  have hw' (i) (hi : i ∈ J) : |w i| ≤ R :=
    (abs_of_nonneg (le_trans (by norm_num : (0:ℝ) ≤ 4) (hw i hi).1)).trans_le (hw i hi).2
  exact ⟨hw,write_norm_errors J x w (G x) hn₁.le hn₂.le (hΓ x) le_rfl,
    fun i => write_image_error J x w (G x) i (hc₁ i).le le_rfl,
    fun i => write_adjoint_error J x w (G x) i hR hw' (hc₂ i).le le_rfl,
    fun i j hk ρ => write_score_error J x w (G x) hJ i j hA hR hw' hk le_rfl (hs i j).le⟩
end CausalEraseGatesRaiseLinearAttentionRecall
