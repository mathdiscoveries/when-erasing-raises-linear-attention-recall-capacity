/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.CorrectionTest

/-!
# A separate exceptional set for the direction of a test
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d : ℕ} [NeZero r] [NeZero d]
  (G : Matrix (Fin r) (Fin d) ℝ) {c T R B p a u : ℝ}
local notation "Ω" => Direction d × Direction r
local notation "μ" => (Measure.prod (spherical d) (spherical r))
local notation "w" => (fun (z : Ω) => c - (r:ℝ)*d/T *
  (WithLp.ofLp (Subtype.val (Prod.snd z)) ⬝ᵥ (G *ᵥ WithLp.ofLp (Subtype.val (Prod.fst z)))))
local notation "Y₀" => (fun (z : Ω) => w z • vecMulVec
  (WithLp.ofLp (Subtype.val (Prod.snd z))) (WithLp.ofLp (Subtype.val (Prod.fst z))))

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "M" => (fun (x : ι → Ω) =>
  (∑ i, Y₀ (x i)) + ((Fintype.card ι:ℝ)/T) • G)
theorem weighted_test (hb : ∀ z, |w z| ≤ B) 
    (ht : (μ).real {z | R < |w z|} ≤ p) (hp : 0 ≤ p) (ha : 0 < a)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (f : Matrix (Fin r) (Fin d) ℝ →ₗ[ℝ] H) {A : Set (Ω)} {q : ℝ}
    (hA : (μ).real A ≤ q) (h₁ : ∀ z, ‖f (Y₀ z)‖ ≤ |w z|)
    (h₂ : ∀ z, |w z| ≤ R → z ∉ A → ‖f (Y₀ z)‖ ≤ u)
    (hu : u ≤ a/4)
    (hv : Fintype.card ι * u^2 + Fintype.card ι * ((p+q) * B^2) ≤ (a/4)^2) (s : ℝ) :
    (Measure.pi fun _ : ι => μ).real {x | a*s ≤ ‖f (M x)‖} ≤
      (exp (1-s) + Fintype.card ι*(p+q)) * exp (5/16) := by
  let _ := spherical_probability r
  let _ := spherical_probability d
  have hq : 0 ≤ q := le_trans measureReal_nonneg hA
  have htail : (μ).real {z | u < ‖f (Y₀ z)‖} ≤ p + q := by
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
      ((measureReal_union_le {z : Ω | R < |w z|} A).trans (add_le_add ht hA))
    intro z hz
    exact or_iff_not_imp_right.mpr fun h => lt_of_not_ge fun h' => (not_lt.mpr (h₂ z h' h)) hz
  exact correction_test (ι := ι) (c := c) (T := T) G f (fun z => (h₁ z).trans (hb z))
    htail ha (add_nonneg hp hq) hu hv s
end CausalEraseGatesRaiseLinearAttentionRecall
