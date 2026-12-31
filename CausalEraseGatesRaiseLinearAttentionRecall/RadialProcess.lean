/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Refresh
public import CausalEraseGatesRaiseLinearAttentionRecall.Drift

/-!
# Concentration for vector martingales driven by independent samples
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
variable {ι α E : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (μ : Measure α) [IsProbabilityMeasure μ]

/-- Expose one driving variable at a time. The state before each update
and the other step parameters are held fixed in its section integral. -/
theorem radial_process (S : ℕ → (ι → α) → E) (T : ℕ)
    (hS : ∀ n ≤ T, AEStronglyMeasurable (S n) (Measure.pi fun _ : ι => μ))
    (h0 : ∀ x, S 0 x = 0) (v : ℕ → ℝ) (hv : ∀ n < T, 0 ≤ v n)
    {p : ℝ} (hp : 0 ≤ p)
    (hstep : ∀ n < T, ∃ i : ι, ∀ x : ι → α,
      let Y := fun t => S (n+1) (Function.update x i t) - S n x
      Integrable Y μ ∧ Integrable (fun t => ‖Y t‖^2) μ ∧
      (∫ t, Y t ∂μ) = 0 ∧ (∫ t, ‖Y t‖^2 ∂μ) ≤ v n ∧
      μ.real {t | 1/2 < ‖Y t‖} ≤ p ∧ MeasurableSet {t | 1/2 < ‖Y t‖})
    (s : ℝ) (hmeas : MeasurableSet {x | s ≤ ‖S T x‖}) :
    (Measure.pi fun _ : ι => μ).real {x | s ≤ ‖S T x‖} ≤
      (exp (1-s) + T*p) * exp (5*∑ n ∈ Finset.range T, v n) := by
  let ν := Measure.pi fun _ : ι => μ
  let F (n : ℕ) (x : ι → α) := min (exp (√(1+‖S n x‖^2)-s)) 1
  have hi (n : ℕ) (hn : n ≤ T) : Integrable (F n) ν :=
    radial_integrable (hS n hn) s
  have he (n : ℕ) (hn : n ≤ T) : (∫ x, F n x ∂ν) ≤
      (exp (1-s) + n*p) * exp (5*∑ k ∈ Finset.range n, v k) := by
    induction n with
    | zero =>
      simp [F,h0,ν]
    | succ n ih =>
      obtain ⟨i,h⟩ := hstep n hn
      have hn' := Nat.le_of_succ_le hn
      have hc : Integrable (fun x => F n x * exp (5*v n) + p) ν :=
        ((hi n hn').mul_const _).add (integrable_const _)
      rw [integral_refresh μ i (hi _ hn)]
      refine (integral_mono_of_nonneg (ae_of_all _ fun x =>
        integral_nonneg (fun t => le_min (exp_pos _).le zero_le_one)) hc
          (ae_of_all _ fun x => ?_)).trans ?_
      · obtain ⟨hy,hs,hm,hv',hp',hb⟩ := h x
        simpa [F,add_sub_cancel,add_sub_cancel_left, add_comm (S n x)] using radial_drift (S n x) s hy hs hm hv' hp' hb
      rw [integral_add ((hi n hn').mul_const _) (integrable_const _),integral_mul_const,
        integral_const,probReal_univ,one_smul,Finset.sum_range_succ,mul_add,exp_add,Nat.cast_succ]
      have ha : 1 ≤ exp (5*((∑ k ∈ Finset.range n, v k)+v n)) := by
        apply Real.one_le_exp_iff.mpr
        exact mul_nonneg (by norm_num) (add_nonneg
          (Finset.sum_nonneg fun k hk => hv k ((Finset.mem_range.mp hk).trans_le hn'))
          (hv n hn))
      rw [mul_add,exp_add] at ha
      refine (add_le_add (mul_le_mul_of_nonneg_right (ih hn') (exp_pos _).le)
        (le_mul_of_one_le_right hp ha)).trans (le_of_eq ?_)
      ring
  rw [← integral_indicator_one hmeas]
  refine (integral_mono_of_nonneg ?_ (hi T le_rfl) ?_).trans (he T le_rfl)
  · exact ae_of_all _ fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  refine ae_of_all _ fun x => ?_
  by_cases hx : s ≤ ‖S T x‖
  · rw [Set.indicator_of_mem (show x ∈ {x | s ≤ ‖S T x‖} from hx)]
    exact le_min (Real.one_le_exp_iff.mpr (sub_nonneg.mpr (hx.trans
      (Real.le_sqrt_of_sq_le (by linarith))))) le_rfl
  rw [Set.indicator_of_notMem (show x ∉ {x | s ≤ ‖S T x‖} from hx)]
  exact le_min (exp_pos _).le zero_le_one

end CausalEraseGatesRaiseLinearAttentionRecall
