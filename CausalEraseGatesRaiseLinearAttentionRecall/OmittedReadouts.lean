/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.WritesOn

/-!
# Readout bounds on the omitted writes away from the test indices
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
variable {r d m p q : ℕ} [NeZero r] [NeZero d] [NeZero q]

theorem measurable_fresh_image_upper (i : Fin m) (M : Sample r d m → Matrix (Fin p) (Fin q) ℝ)
    (hm : Measurable M)
    (hf : ∀ x y, (∀ j, j ≠ i → x j = y j) → M x = M y)
    (v : Direction d × Direction r → Direction q)
    (hc : Continuous v)
    (hv : MeasurePreserving v ((spherical d).prod (spherical r)) (spherical q))
    (s : ℝ) :
    (sampleLaw r d m).real {x | s * ((M x)ᵀ*M x).trace <
      (q:ℝ) * ∑ j, (M x *ᵥ (v (x i)).val) j ^ 2} ≤ √2 * exp (-s/4) := by
  let _ := spherical_probability r
  let _ := spherical_probability d
  let _ := spherical_probability q
  refine fresh_section ((spherical d).prod (spherical r)) i M hf
    (fun B => {z | s * (Bᵀ*B).trace <
      (q:ℝ) * ∑ j, (B *ᵥ (v z).val) j ^ 2}) ?_ ?_ (by positivity) ?_
  · intro B
    simp only [mulVec,dotProduct]
    exact measurableSet_lt measurable_const (by fun_prop)
  · simp only [Set.mem_ofPred_eq,mulVec,dotProduct,trace,diag_apply,mul_apply,transpose_apply]
    exact measurableSet_lt (by fun_prop) (by fun_prop)
  intro x
  have he := image_tail (M x) s
  simp only [dotProduct,← sq] at he
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (hv.measure_preimage_le
    {u | s * ((M x)ᵀ*M x).trace <
      (q:ℝ) * ∑ j, (M x *ᵥ u.val) j ^ 2})).trans he


theorem fresh_image_upper (i : Fin m) (M : Sample r d m → Matrix (Fin p) (Fin q) ℝ)
    (hm : Continuous M)
    (hf : ∀ x y, (∀ j, j ≠ i → x j = y j) → M x = M y)
    (v : Direction d × Direction r → Direction q)
    (hc : Continuous v)
    (hv : MeasurePreserving v ((spherical d).prod (spherical r)) (spherical q))
    (s : ℝ) :
    (sampleLaw r d m).real {x | s * ((M x)ᵀ*M x).trace <
      (q:ℝ) * ∑ j, (M x *ᵥ (v (x i)).val) j ^ 2} ≤ √2 * exp (-s/4) :=
  measurable_fresh_image_upper i M hm.measurable hf v hc hv s

/-- A common event for the matrix after removing the query and competitor.
Allowing equal indices also covers the one-item deletion. -/
theorem omitted_readouts {I : Finset (Fin m)} {i j : Fin m} (hi : i ∉ I) (hj : j ∉ I)
    {A L : ℝ} (ha : 0 < A) (h : 40*L ≤ (d:ℝ)*A^2) (s : ℝ) :
    (sampleLaw r d m).real {x |
      let B := writesOn I x
      let V := s * (Bᵀ*B).trace
      let D := ∑ b, (Bᵀ *ᵥ (x j).2.val) b ^ 2
      ¬ ((d:ℝ) * (∑ b, (B *ᵥ (x i).1.val) b ^ 2) ≤ V ∧
        (r:ℝ) * D ≤ V ∧ |(x j).2.val ⬝ᵥ (B *ᵥ (x i).1.val)| ≤ A * √D)} ≤
      2 * (√2 * exp (-s/4)) + 2 * exp (-(20*L)) := by
  let _ := spherical_probability r
  let _ := spherical_probability d
  let _ := sampleLaw_probability r d m
  have hc := writes_continuous (r := r) (d := d) I
  have h1 := fresh_image_upper i _ hc (writes_fixed hi) Prod.fst continuous_fst
    measurePreserving_fst s
  have h2 := fresh_image_upper j _ hc.matrix_transpose
    (fun x y he => congrArg transpose (writes_fixed hj x y he))
    Prod.snd continuous_snd measurePreserving_snd s
  have h3 := late_score (r := r) (d := d) j i (writes_entry I) (writes_fixed hi) ha h
  have ht (x : Sample r d m) :
      (writesOn I x * (writesOn I x)ᵀ).trace = ((writesOn I x)ᵀ * writesOn I x).trace :=
    trace_mul_comm _ _
  simp only [transpose_transpose,ht] at h2
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add ((measureReal_union_le _ _).trans (add_le_add h1 h2)) h3).trans (by linarith)))
  intro x hx
  simp only [Set.mem_union,Set.mem_ofPred_eq]
  by_contra! hn
  exact hx ⟨hn.1.1,hn.1.2,hn.2⟩
end CausalEraseGatesRaiseLinearAttentionRecall
