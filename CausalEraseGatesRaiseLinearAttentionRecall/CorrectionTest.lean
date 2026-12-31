/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.TestedSum
public import CausalEraseGatesRaiseLinearAttentionRecall.RankMean
public import CausalEraseGatesRaiseLinearAttentionRecall.Frobenius
public import CausalEraseGatesRaiseLinearAttentionRecall.GateTail
public import CausalEraseGatesRaiseLinearAttentionRecall.PairTail

/-!
# Exact drift in tests of the correction writes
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

omit [NeZero r] [NeZero d] in
theorem weight_continuous : Continuous w := by
  simp only [dotProduct,mulVec]
  fun_prop

omit [NeZero r] [NeZero d] in
theorem weight_absolute {Γ : ℝ} (hΓ : √((Gᵀ*G).trace) ≤ Γ) (z : Ω) :
    |w z| ≤ |c| + |(r:ℝ)*d/T| * Γ := by
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((unit_bilinear G z.1 z.2).trans hΓ) (abs_nonneg _)

variable {ι H : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- A test may use the key and value fixed by deleting up to two indices.
The centering multiplier is the remaining number of writes divided by T. -/
theorem correction_test (f : Matrix (Fin r) (Fin d) ℝ →ₗ[ℝ] H)
    (hb : ∀ x, ‖f (Y₀ x)‖ ≤ B) (ht : (μ).real {x | u < ‖f (Y₀ x)‖} ≤ p)
    (ha : 0 < a) (hp : 0 ≤ p) (hu : u ≤ a/4)
    (hv : Fintype.card ι * u^2 + Fintype.card ι * (p * B^2) ≤ (a/4)^2) (s : ℝ) :
    (Measure.pi fun _ : ι => μ).real {x |
      a*s ≤ ‖f ((∑ i, Y₀ (x i)) + ((Fintype.card ι:ℝ)/T) • G)‖} ≤
      (exp (1-s) + Fintype.card ι*p) * exp (5/16) := by
  let _ := spherical_probability r
  let _ := spherical_probability d
  have hy : Continuous Y₀ := (weight_continuous G (c := c) (T := T)).smul rank_continuous
  have hm : Measurable fun x => f (Y₀ x) :=
    (f.continuous_of_finiteDimensional.comp hy).measurable
  have h := tested_sum μ f (Y := Y₀)
    (hy.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hm hb ht ha hp hu hv s
  have he : (∫ t, Y₀ t ∂μ) = -(T⁻¹ • G) := correction_mean G c T
  rw [he] at h
  simpa only [smul_neg,smul_smul,sub_neg_eq_add,div_eq_mul_inv] using h
end CausalEraseGatesRaiseLinearAttentionRecall
