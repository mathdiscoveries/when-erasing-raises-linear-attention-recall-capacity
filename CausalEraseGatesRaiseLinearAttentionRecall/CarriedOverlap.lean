/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.CarriedAll
public import CausalEraseGatesRaiseLinearAttentionRecall.KeySection
public import CausalEraseGatesRaiseLinearAttentionRecall.PSD
public import CausalEraseGatesRaiseLinearAttentionRecall.PairTail

/-!
# Off-diagonal coherence for suffix transformations
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
open scoped InnerProductSpace RealInnerProductSpace Matrix.Norms.L2Operator
variable {r d m : ℕ} [NeZero r] [NeZero d] {A : ℝ}

theorem key_test (j : Fin m) (u : Sample r d m → EuclideanSpace ℝ (Fin d))
    (hm : Measurable u)
    (hf : ∀ x y, (∀ i, i ≠ j → x i = y i) → (x j).2 = (y j).2 → u x = u y)
    (ha : 0 ≤ A) :
    (sampleLaw r d m).real {x | ¬ |⟪u x,(x j).1.val⟫_ℝ| ≤ A*‖u x‖} ≤
      2*exp (-(d:ℝ)*A^2/2) := by
  let _ := spherical_probability d
  refine key_section {j} (MeasurableSet.compl (measurableSet_le
    (show Measurable fun x => |⟪u x,(x j).1.val⟫_ℝ| by fun_prop)
      (measurable_const.mul hm.norm))) (by positivity) ?_
  intro z
  obtain ⟨v,hv⟩ := unit_factor (u z)
  have he := (measurePreserving_eval (fun _ : Fin m => spherical d) j).measure_preimage_le
    {x | A ≤ |⟪v.val,x.val⟫_ℝ|}
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((ENNReal.toReal_mono (measure_ne_top _ _) he).trans (abs_cap v ha))
  intro x hx
  let y : Sample r d m := fun i => (if i ∈ ({j} : Finset (Fin m)) then x i else (z i).1, (z i).2)
  have hy : u y = u z := hf _ _ (fun i hi => by simp [y,hi]) rfl
  have hj : (y j).1 = x j := by simp [y]
  change ¬ |⟪u y,(y j).1.val⟫_ℝ| ≤ A*‖u y‖ at hx
  rw [hy,hj,← hv,real_inner_smul_left,abs_mul,abs_of_nonneg (norm_nonneg _),
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    mem_sphere_zero_iff_norm.mp v.property,mul_one,mul_comm A] at hx
  change A ≤ |⟪v.val,(x j).val⟫_ℝ|
  exact le_of_not_gt fun h => hx (mul_le_mul_of_nonneg_left h.le (norm_nonneg _))

theorem failure_univ {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
    [IsFiniteMeasure μ] {P : Ω → ι → Prop} {p : ℝ} (h : ∀ i, μ.real {x | ¬ P x i} ≤ p) :
    μ.real {x | ¬ ∀ i, P x i} ≤ Fintype.card ι*p := by
  simpa only [Finset.mem_univ,forall_true_left,Finset.card_univ]
    using bad_family μ Finset.univ P (fun i _ => h i)

/-- The suffix may depend on the query key. Only the propagated key
itself must be withheld from the suffix. -/
theorem carried_overlap (J : Finset (Fin m))
    (P : Sample r d m → J → Matrix (Fin d) (Fin d) ℝ)
    (hm : ∀ t, Measurable fun x => P x t)
    (hf : ∀ (t : J) x y, (∀ i, i ≠ t.val → x i = y i) → (x t.val).2 = (y t.val).2 →
      P x t = P y t)
    (hp : ∀ x t i, ‖(P x t).toEuclideanLin (x i).1.val‖ ≤ 1)
    (ha : 0 ≤ A) :
    (sampleLaw r d m).real {x | ¬ ∀ i (t : J), t.val ≠ i →
      |⟪(x i).1.val,((P x t)ᵀ).toEuclideanLin (x t.val).1.val⟫_ℝ| ≤ A} ≤
      m*(Fintype.card J*(2*exp (-(d:ℝ)*A^2/2))) := by
  let _ := sampleLaw_probability r d m
  refine failure_all fun i => ?_
  refine failure_univ fun t => ?_
  by_cases ht : t.val = i
  · simp only [ht,ne_eq,not_true_eq_false,false_implies,Set.ofPred_false,measureReal_empty]
    positivity
  have hh := key_test t.val (fun x => (P x t).toEuclideanLin (x i).1.val)
    (repair_eval_measurable (hm t)
      (show Measurable fun x : Sample r d m => (x i).1 by fun_prop))
    (fun x y h h' => by rw [hf t x y h h',h i (Ne.symm ht)]) ha
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hh
  intro x hx h
  apply hx
  intro _
  rw [← conjTranspose_eq_transpose_of_trivial,Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_right]
  exact le_trans h (mul_le_of_le_one_right ha (hp x t i))
end CausalEraseGatesRaiseLinearAttentionRecall
