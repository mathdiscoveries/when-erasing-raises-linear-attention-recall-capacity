/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.FailureBudget
public import CausalEraseGatesRaiseLinearAttentionRecall.WriteFinite
public import CausalEraseGatesRaiseLinearAttentionRecall.WriteBudget

/-!
# Joint write tests at logarithmic scales
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d m : ℕ} [NeZero r] [NeZero d] (J : Finset (Fin m))
  (G : Sample r d m → Matrix (Fin r) (Fin d) ℝ)
  (hm : Measurable G) (hf : ∀ x y, (∀ i, i ∉ J → x i = y i) → G x = G y)
  {c R : ℝ}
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
set_option maxHeartbeats 1100000 in
include hm hf in
/-- Section 3.6 with concentration scale s and the logarithmic bounds
on the weight envelope and the cutoff. -/
theorem write_specialized {Γ L u₀ s : ℝ}
    (hJ : 0 < J.card) (hm' : 0 < m) (hm'' : log m ≤ L)
    (hu : 1 ≤ u₀) (hd : 10000000*u₀ ≤ log d) (hr : 10000000*u₀ ≤ log r)
    (he : L = log r+log d) (ht' : log J.card ≤ L)
    (hs : 10000*L ≤ s) (hs' : log s ≤ u₀)
    (hΓ : ∀ x, √(((G x)ᵀ*G x).trace) ≤ Γ) (hΓ₁ : 0 < Γ) (hΓ₂ : log Γ ≤ L/2)
    (hc : c = 4 + s*(√((r:ℝ)*d)*Γ/J.card))
    (hR : 0 < R) (hR' : log R ≤ log d/2-30000*u₀)
    (hT : log J.card + 2*log R ≤ L-60000*u₀)
    (hR₁ : 4 + 2*s*(√((r:ℝ)*d)*Γ/J.card) ≤ R) :
    let a := exp (L/2-20000*u₀)
    let b := exp (max (log d) (log r)/2-20000*u₀)
    let e := exp (log r/2-20000*u₀)
    let f := exp (log d/2-20000*u₀)
    let g := exp (-20000*u₀)
    let A := √(s/d)
    let p := exp (-2000*L)
    let B := exp (3*L)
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
          2/(J.card:ℝ)*|ρ|)} ≤ exp (-50*L) := by
  intro a b e f g A p B
  have dpos := NeZero.pos d
  have rpos := NeZero.pos r
  have hL : 100*u₀ ≤ L := by linarith
  have hl : 1 ≤ L := by linarith
  have hs₀ : 0 < s := by linarith
  have ht : (1:ℝ) ≤ J.card := by exact_mod_cast hJ
  have h₀ := projection_budget (d := (d:ℝ)) (by positivity) hs₀ hs' hl hs
  have h₁ := projection_budget (d := (r:ℝ)) (by positivity) hs₀ hs' hl hs
  have h₂ := write_noise_budget hu hd hr he ht ht' hR hT h₀.1 h₀.2.1 h₁.1 h₁.2.1
    h₀.2.2.2 h₁.2.2.2 rfl rfl
  have h₃ := write_operator_budget (r := (r:ℝ)) (d := (d:ℝ)) hu (T := (J.card:ℝ)) (by positivity)
    (by positivity) (by positivity) he hR hR' hT
  have h₄ : |c| + |(r:ℝ)*d/J.card| * Γ ≤ B := by
    rw [hc]
    exact weight_absolute_budget hu hL (by positivity) (by positivity) he ht hs₀ hs' hΓ₁ hΓ₂
  obtain ⟨h1,h2,⟨h3,h4⟩,⟨h5,h6⟩,h7,h8⟩ := h₂
  refine (write_finite J G hm hf hJ hs₀.le hΓ hc hR₁ h₄ (weight_tail_budget hl hs)
    hR.le (exp_pos _) (exp_pos _).le (exp_pos _) (exp_pos _) (exp_pos _) (exp_pos _)
    h₀.1.le h₁.1.le h1 h2 h₃.1 h₃.2.1 h₃.2.2 h3 h4 h5 h6 h7 h8 s).trans ?_
  exact write_failure_budget hl hs (by positivity) ht' (by positivity) hm''
    (by positivity) (by linarith) (by positivity) (by linarith) (by positivity)
    (by rw [log_exp]; linarith) (by positivity) (by linarith [h₀.2.2.2])
    (by positivity) (by linarith [h₁.2.2.2])
end CausalEraseGatesRaiseLinearAttentionRecall
