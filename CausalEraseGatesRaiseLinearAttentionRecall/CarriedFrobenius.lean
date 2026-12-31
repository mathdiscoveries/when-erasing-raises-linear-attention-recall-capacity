/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.CarriedMean
public import CausalEraseGatesRaiseLinearAttentionRecall.NormBounds

/-!
# Matrix and column concentration with carried keys
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {r d : ℕ} [NeZero r] {a B : ℝ}

theorem carried_frobenius (k : ι → EuclideanSpace ℝ (Fin d)) (hk : ∀ i, ‖k i‖ ≤ B)
    (ha : 0 < a) (hu : B ≤ a/4)
    (hv : Fintype.card ι * B^2 ≤ (a/4)^2) (s : ℝ) :
    let W := fun x : ι → Direction r => ∑ i, vecMulVec (x i).val (k i).ofLp
    (Measure.pi fun _ : ι => spherical r).real
      {x | a*s ≤ √(((W x)ᵀ*W x).trace)} ≤ exp (1-s) * exp (5/16) := by
  let _ := spherical_probability r
  let X (i : ι) (v : Direction r) := vecMulVec v.val (k i).ofLp
  have hc (i) : Continuous (X i) := by
    apply continuous_matrix
    intro l j
    simp only [X,vecMulVec_apply]
    fun_prop
  have hi (i) := (hc i).integrable_of_hasCompactSupport (μ := spherical r)
    (HasCompactSupport.of_compactSpace _)
  have hh := sparse_frobenius (spherical r) (fun i => (hc i).measurable) hi
    (fun i v => (sparse_rank_norm v (k i)).trans_le (hk i)) (carried_support X) ha hu hv s
  simpa only [X,carried_mean,sub_zero] using hh

/-- Encode a column test by placing it in the span of one unit row. -/
theorem carried_vector (z : Direction d) (c : ι → ℝ) (hc : ∀ i, |c i| ≤ B)
    (ha : 0 < a) (hu : B ≤ a/4)
    (hv : Fintype.card ι * B^2 ≤ (a/4)^2) (s : ℝ) :
    (Measure.pi fun _ : ι => spherical r).real
      {x | a*s ≤ ‖∑ i, c i • (x i).val‖} ≤ exp (1-s) * exp (5/16) := by
  let _ := spherical_probability r
  have hb (i) : ‖c i • z.val‖ ≤ B := by
    rw [norm_smul,Real.norm_eq_abs,mem_sphere_zero_iff_norm.mp z.property,mul_one]
    exact hc i
  refine (measureReal_mono ?_).trans (carried_frobenius (r := r) _ hb ha hu hv s)
  intro x hx
  let v := ∑ i, c i • (x i).val
  have he : ∑ i, vecMulVec (x i).val (c i • z.val).ofLp = vecMulVec v.ofLp z.val := by
    ext l j
    simp only [Matrix.sum_apply,vecMulVec_apply,v,WithLp.ofLp_sum,Finset.sum_apply,WithLp.ofLp_smul,Pi.smul_apply,
      smul_eq_mul,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Set.mem_ofPred_eq]
  dsimp only
  rw [he,← frobenius_trace,← frobenius_norm_transpose,transpose_vecMulVec,frobenius_trace,
    sparse_rank_norm z v]
  exact hx
end CausalEraseGatesRaiseLinearAttentionRecall
