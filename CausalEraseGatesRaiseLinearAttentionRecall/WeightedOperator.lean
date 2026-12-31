/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.CorrectionTest
public import CausalEraseGatesRaiseLinearAttentionRecall.RankConcentration
public import CausalEraseGatesRaiseLinearAttentionRecall.LatePair

/-!
# Operator estimate with the true mean of the unbounded-range rule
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

/-- Use the truncated coefficient only inside the concentration argument.
On the original range event the sum is unchanged. -/
theorem weighted_operator (hb : ∀ z, |w z| ≤ B) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (ht : (μ).real {z | R < |w z|} ≤ p) (ha : 0 < a)
    (hu : R ≤ a/128) (hr : Fintype.card ι * (R^2/r) ≤ a^2/48)
    (hd : Fintype.card ι * (R^2/d) ≤ a^2/48) (s : ℝ) :
    (Measure.pi fun _ : ι => μ).real {x | a*s + Fintype.card ι * (p*B) ≤ ‖M x‖} ≤
      4 * (r + d : ℝ) * exp (-s) + Fintype.card ι*p := by
  let _ := spherical_probability r
  let _ := spherical_probability d
  let E := {z : Ω | |w z| ≤ R}
  let b := E.indicator w
  let X := fun z : Ω => b z • vecMulVec z.2.val z.1.val
  have hw : Continuous w := weight_continuous G
  have hm : MeasurableSet E := measurableSet_le hw.abs.measurable measurable_const
  have hb' (z) : |b z| ≤ R := by
    by_cases h : z ∈ E
    · rw [show b z = w z from Set.indicator_of_mem h w]
      exact h
    simp only [b,Set.indicator_of_notMem h,abs_zero,hR]
  have he : X = E.indicator Y₀ := by
    funext z
    by_cases h : z ∈ E <;> simp [X,b,h]
  have hi : Integrable Y₀ μ :=
    (hw.smul rank_continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hn (z : Ω) : ‖Y₀ z‖ ≤ B := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (rank_norm _ _)).trans (hb z)
  have bias : ‖(∫ z, X z ∂μ) - (∫ z, Y₀ z ∂μ)‖ ≤ p*B := by
    rw [he,integral_indicator hm,norm_sub_rev]
    refine (norm_integral_sub_setIntegral_le (Eventually.of_forall hn) hm hi).trans
      (mul_le_mul_of_nonneg_right ?_ hB)
    simpa only [E,Set.compl_ofPred,not_le] using ht
  have ht' := rank_concentration (J := ι) (v := fun z : Ω => z.2) (k := fun z => z.1)
    (show MeasurePreserving Prod.snd μ (spherical r) from measurePreserving_snd)
    measurePreserving_fst («w» := fun _ => b) (fun _ => hw.measurable.indicator hm)
    (b := fun _ => R) (fun _ => hb') ha (fun _ => hu)
    (by simpa using hr) (by simpa using hd) s
  have ht'' := bad_family (Measure.pi fun _ : ι => μ) Finset.univ (fun x i => x i ∈ E)
    (a := p) fun i _ => by
      refine (ENNReal.toReal_mono (measure_ne_top _ _)
        ((measurePreserving_eval (fun _ : ι => μ) i).measure_preimage_le Eᶜ)).trans ?_
      change (μ).real Eᶜ ≤ p
      simpa only [E,Set.compl_ofPred,not_le] using ht
  rw [Finset.card_univ] at ht''
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add ht' ht''))
  intro x hx
  refine or_iff_not_imp_right.mpr fun h => ?_
  have hz (i) : X (x i) = Y₀ (x i) := by
    rw [he,Set.indicator_of_mem ((not_not.mp h) i (Finset.mem_univ _))]
  change a*s ≤ ‖∑ i, (X (x i) - ∫ z, X z ∂μ)‖
  simp only [hz,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ]
  have eq : M x = ((∑ i, Y₀ (x i)) - (Fintype.card ι:ℝ) • (∫ z, X z ∂μ)) +
      (Fintype.card ι:ℝ) • ((∫ z, X z ∂μ) - ∫ z, Y₀ z ∂μ) := by
    rw [show (∫ z, Y₀ z ∂μ) = -(T⁻¹ • G) from correction_mean G c T,
      smul_sub,smul_neg,smul_smul,div_eq_mul_inv (Fintype.card ι:ℝ) T]
    abel
  have le := le_trans hx ((congrArg norm eq).trans_le (norm_add_le _ _))
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)] at le
  exact le_of_add_le_add_right (le.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left bias (Nat.cast_nonneg _))))
end CausalEraseGatesRaiseLinearAttentionRecall
