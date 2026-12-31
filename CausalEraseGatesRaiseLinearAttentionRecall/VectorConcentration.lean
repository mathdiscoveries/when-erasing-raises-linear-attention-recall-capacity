/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.RadialProcess
public import CausalEraseGatesRaiseLinearAttentionRecall.VectorVariance

/-!
# A vector concentration inequality with exceptional increments
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
variable {ι α E : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  (μ : Measure α) [IsProbabilityMeasure μ]

/-- Section 1.5 for the vector and Frobenius estimates on product samples.
One can choose any positive a at least four times both the increment
cutoff and the square root of the total second moment bound. -/
theorem vector_concentration (S : ℕ → (ι → α) → E) (T : ℕ)
    (hS : ∀ n ≤ T, Measurable (S n))
    (h0 : ∀ x, S 0 x = 0) (v : ℕ → ℝ) (hv : ∀ n < T, 0 ≤ v n)
    {a p : ℝ} (ha : 0 < a) (hp : 0 ≤ p)
    (hb : ∑ n ∈ Finset.range T, v n ≤ (a/4)^2)
    (hstep : ∀ n < T, ∃ i : ι, ∀ x : ι → α, ∃ Y : α → E,
      Measurable Y ∧ Integrable Y μ ∧ Integrable (fun t => ‖Y t‖^2) μ ∧
      (∫ t, ‖Y t‖^2 ∂μ) ≤ v n ∧ μ.real {t | a/4 < ‖Y t‖} ≤ p ∧
      ∀ t, S (n+1) (Function.update x i t) = S n x + (Y t - ∫ z, Y z ∂μ))
    (s : ℝ) :
    (Measure.pi fun _ : ι => μ).real {x | a*s ≤ ‖S T x‖} ≤
      (exp (1-s) + T*p) * exp (5/16) := by
  let U (n : ℕ) (x : ι → α) := a⁻¹ • S n x
  have hu (n) (hn : n ≤ T) : Measurable (U n) := (hS n hn).const_smul _
  have heq : {x | a*s ≤ ‖S T x‖} = {x | s ≤ ‖U T x‖} := by
    ext x
    simp only [Set.mem_ofPred_eq,U,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le),
      inv_mul_eq_div,le_div_iff₀ ha,mul_comm a]
  rw [heq]
  refine (radial_process μ U T (fun n hn => (hu n hn).aestronglyMeasurable)
    (fun x => by simp [U,h0]) (fun n => (a⁻¹)^2*v n)
    (fun n hn => mul_nonneg (sq_nonneg _) (hv n hn)) hp ?_ s
    (measurableSet_le measurable_const (hu T le_rfl).norm)).trans ?_
  · intro n hn
    obtain ⟨i,hi⟩ := hstep n hn
    refine ⟨i,fun x => ?_⟩
    obtain ⟨Y,hm,hy,h2,hv',hp',he⟩ := hi x
    have hvn := (Finset.single_le_sum (f := v)
      (fun k hk => hv k (Finset.mem_range.mp hk)) (Finset.mem_range.mpr hn)).trans hb
    have eq : (fun t => U (n+1) (Function.update x i t) - U n x) =
        fun t => a⁻¹ • (Y t - ∫ z, Y z ∂μ) := by
      funext t
      simp [U,he,smul_add]
    rw [eq]
    exact scaled_increment hm hy h2 ha hv' hvn hp'
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Finset.mul_sum]
  apply exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left hb (sq_nonneg a⁻¹)
  have e : (a⁻¹)^2*(a/4)^2 = 1/16 := by field_simp; ring
  linarith

end CausalEraseGatesRaiseLinearAttentionRecall
