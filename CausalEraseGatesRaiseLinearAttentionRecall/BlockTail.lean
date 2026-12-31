/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.OperatorNet
public import CausalEraseGatesRaiseLinearAttentionRecall.LinearVector

/-!
# Simultaneous linear tests against independent keys with repeated poles
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
variable {n d m l : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "K" => EuclideanSpace ℝ (Fin d)
local notation "A" => (V →L[ℝ] K)
local notation "B" => (Fin l → V)

theorem block_tail [NeZero d] {a : ℝ} (ha : 0 ≤ a)
    (f : Fin m → K) (hf : ∀ i, ‖f i‖ ≤ 1) :
    (Measure.pi fun _ : Fin m => spherical d).real
      {y | (m:ℝ)*a < |∑ i, ⟪f i,(y i).val⟫_ℝ|} ≤
      2*Real.exp (-(m:ℝ)*d*a^2/2) := by
  let _ := spherical_probability d
  have hd := NeZero.pos d
  let μ := Measure.pi fun _ : Fin m => spherical d
  let _ : IsProbabilityMeasure μ := by unfold μ; infer_instance
  let t := (d:ℝ)*a
  have ht : 0 ≤ t := by unfold t; positivity
  have H (g : Fin m → K) (hg : ∀ i, ‖g i‖ ≤ 1) :
      μ.real {y | (m:ℝ)*a < ∑ i, ⟪g i,(y i).val⟫_ℝ} ≤
      Real.exp (-(m:ℝ)*d*a^2/2) := by
    let F (y : Fin m → Direction d) := Real.exp (∑ i, ⟪t • g i,(y i).val⟫_ℝ)
    have hi : Integrable F μ :=
      (show Continuous F by unfold F; fun_prop).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    apply le_of_mul_le_mul_left _ (Real.exp_pos (t*(m*a)))
    refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (Real.exp_pos _).le).trans
      ((mul_meas_ge_le_integral_of_nonneg (f := F)
        (.of_forall fun _ => (Real.exp_pos _).le) hi _).trans
          ((product_linear (fun i => t • g i)).trans ?_))
    · intro y hy
      apply Real.exp_le_exp.mpr
      simp only [real_inner_smul_left,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (le_of_lt hy) ht
    rw [← Real.exp_add,Real.exp_le_exp]
    have hh : ∑ i, ‖t • g i‖^2 ≤ ∑ _i : Fin m, t^2 := by
      refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [norm_smul,Real.norm_of_nonneg ht]
      exact mul_le_of_le_one_right ht (hg i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    refine (div_le_div_of_nonneg_right hh (by positivity : (0:ℝ) ≤ 2*d)).trans_eq ?_
    unfold t
    field_simp
    ring
  rw [two_mul]
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    (add_le_add (H f hf) (H (fun i => -f i) (by simpa))))
  intro y hy
  change (m:ℝ)*a < |∑ i, ⟪f i,(y i).val⟫_ℝ| at hy
  rcases lt_abs.mp hy with h|h
  · exact .inl h
  · right
    simp only [Set.mem_ofPred,inner_neg_left,Finset.sum_neg_distrib]
    linarith

theorem poles_net :
    ∃ s : Finset {u : B // ‖u‖ ≤ 1}, (s.card:ℝ) ≤ 5^(l*n) ∧
      ∀ u : B, ‖u‖ ≤ 1 → ∃ v ∈ s, ‖u-v.val‖ ≤ 1/2 := by
  obtain ⟨s,hs,hc⟩ := ball_net (fun u : {u : B // ‖u‖ ≤ 1} => u.val)
    one_pos (fun u => u.property) (show (0:ℝ) < 1/2 by norm_num)
  have hd : Module.finrank ℝ B = l*n := by simp [Module.finrank_pi_fintype]
  rw [hd] at hs
  refine ⟨s,hs.trans_eq (by norm_num),fun u hu => ?_⟩
  simpa only [dist_eq_norm] using hc ⟨u,hu⟩

end CausalEraseGatesRaiseLinearAttentionRecall
