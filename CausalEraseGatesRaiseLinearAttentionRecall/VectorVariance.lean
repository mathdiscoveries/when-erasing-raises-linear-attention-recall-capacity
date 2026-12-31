/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Drift

/-!
# Centering and scaling of vector-valued increments
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
open scoped InnerProductSpace
variable {α E : Type} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : Measure α} [IsProbabilityMeasure μ]

/-- Express centering in terms of the raw second moment supplied by the gate bounds. -/
theorem vector_variance {Y : α → E} (hy : Integrable Y μ)
    (h2 : Integrable (fun t => ‖Y t‖^2) μ) :
    let m := ∫ t, Y t ∂μ
    Integrable (fun t => ‖Y t - m‖^2) μ ∧
    (∫ t, ‖Y t - m‖^2 ∂μ) = (∫ t, ‖Y t‖^2 ∂μ) - ‖m‖^2 := by
  intro m
  have hi : Integrable (fun t => ⟪m,Y t⟫_ℝ) μ := hy.const_inner m
  have hj : Integrable (fun t => ‖Y t‖^2 - 2*⟪m,Y t⟫_ℝ) μ := h2.sub (hi.const_mul 2)
  have ht (t) : ‖Y t - m‖^2 = ‖Y t‖^2 - 2*⟪m,Y t⟫_ℝ + ‖m‖^2 := by
    rw [norm_sub_sq_real,real_inner_comm]
  simp_rw [ht]
  refine ⟨hj.add (integrable_const _),?_⟩
  rw [integral_add hj (integrable_const _),integral_sub h2 (hi.const_mul _),
    integral_const_mul,integral_inner hy,integral_const,probReal_univ,one_smul]
  change _ - 2 * ⟪m,m⟫_ℝ + _ = _
  rw [real_inner_self_eq_norm_sq]
  ring

theorem scaled_increment [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Y : α → E} (hm : Measurable Y)
    (hy : Integrable Y μ) (h2 : Integrable (fun t => ‖Y t‖^2) μ)
    {a v p : ℝ} (ha : 0 < a) (hv : (∫ t, ‖Y t‖^2 ∂μ) ≤ v) (hb : v ≤ (a/4)^2)
    (hp : μ.real {t | a/4 < ‖Y t‖} ≤ p) :
    let Z := fun t => a⁻¹ • (Y t - ∫ y, Y y ∂μ)
    Integrable Z μ ∧ Integrable (fun t => ‖Z t‖^2) μ ∧
      (∫ t, Z t ∂μ) = 0 ∧ (∫ t, ‖Z t‖^2 ∂μ) ≤ (a⁻¹)^2*v ∧
      μ.real {t | 1/2 < ‖Z t‖} ≤ p ∧ MeasurableSet {t | 1/2 < ‖Z t‖} := by
  intro Z
  let m := ∫ t, Y t ∂μ
  obtain ⟨hz,he⟩ := vector_variance hy h2
  have hm' : ‖m‖ ≤ a/4 := by
    have hnn := integral_nonneg (μ := μ) (fun t => sq_nonneg ‖Y t - m‖)
    rw [he] at hnn
    unfold m
    nlinarith
  have hn (t) : ‖Z t‖ = a⁻¹ * ‖Y t - m‖ := by
    unfold Z m
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  refine ⟨(hy.sub (integrable_const _)).smul a⁻¹,?_,?_,?_,?_,?_⟩
  · simp_rw [hn,mul_pow]
    exact hz.const_mul _
  · unfold Z
    rw [integral_smul,integral_sub hy (integrable_const _),integral_const,
      probReal_univ,one_smul,sub_self,smul_zero]
  · simp_rw [hn,mul_pow]
    rw [integral_const_mul,he]
    exact mul_le_mul_of_nonneg_left ((sub_le_self _ (sq_nonneg _)).trans hv) (by positivity)
  · refine le_trans (measureReal_mono ?_) hp
    intro t ht
    change 1/2 < ‖Z t‖ at ht
    rw [hn,inv_mul_eq_div,lt_div_iff₀ ha] at ht
    change a/4 < ‖Y t‖
    linarith [norm_sub_le (Y t) m]
  · unfold Z
    exact measurableSet_lt measurable_const (by fun_prop)

end CausalEraseGatesRaiseLinearAttentionRecall
