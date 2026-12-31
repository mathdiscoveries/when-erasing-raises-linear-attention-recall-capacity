/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.SparseFrobenius
public import CausalEraseGatesRaiseLinearAttentionRecall.ListEstimates

/-!
# Frozen repair lists and the Frobenius bound
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {r d m D : ℕ} [NeZero r]
  (k : Fin m → Direction d) (L : ι → Direction r → Finset (Fin m))
  (hm : ∀ i j, MeasurableSet {t | j ∈ L i t}) (hl : ∀ i t, (L i t).card ≤ D)

omit [Fintype ι] [DecidableEq ι] [NeZero r] in
include hm in
theorem list_measurable {E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (v : Fin m → E) (i : ι) :
    Measurable (fun t => ∑ j ∈ L i t, v j) := by
  have eq (t) : (∑ j ∈ L i t, v j) =
      ∑ j, ({t | j ∈ L i t} : Set (Direction r)).indicator (fun _ => v j) t := by
    simp [Set.indicator]
  simp_rw [eq]
  exact Finset.measurable_fun_sum _ fun j _ => measurable_const.indicator (hm i j)

omit [Fintype ι] [DecidableEq ι] [NeZero r] in
include hm in
theorem list_rank_measurable (i : ι) :
    Measurable (fun t : Direction r => vecMulVec t.val (∑ j ∈ L i t, (k j).val).ofLp) := by
  have hc : Continuous (fun p : Direction r × EuclideanSpace ℝ (Fin d) =>
      vecMulVec p.1.val p.2.ofLp) := by
    apply continuous_matrix
    intro a b
    simp only [vecMulVec_apply]
    fun_prop
  exact hc.measurable.comp (measurable_id.prodMk (list_measurable L hm (fun j => (k j).val) i))

omit [Fintype ι] [DecidableEq ι] [NeZero r] in
include hl in
theorem list_rank_bound (i : ι) (t : Direction r) :
    ‖vecMulVec t.val (∑ j ∈ L i t, (k j).val).ofLp‖ ≤ (D:ℝ) := by
  have eq : vecMulVec t.val (∑ j ∈ L i t, (k j).val).ofLp =
      ∑ j ∈ L i t, vecMulVec t.val (k j).val := by
    ext a b
    simp [Matrix.sum_apply,vecMulVec_apply,Finset.mul_sum]
  rw [eq]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => rank_norm t (k j)).trans ?_)
  simpa using (show ((L i t).card : ℝ) ≤ D by exact_mod_cast hl i t)

omit [Fintype ι] [DecidableEq ι] in
include hm hl in
theorem list_integrable (i : ι) :
    Integrable (fun t : Direction r => vecMulVec t.val (∑ j ∈ L i t, (k j).val).ofLp)
      (spherical r) := by
  let _ := spherical_probability r
  exact Integrable.of_bound (list_rank_measurable k L hm i).aestronglyMeasurable D
    (ae_of_all _ (list_rank_bound k L hl i))

include hm hl in
/-- The Frobenius part of Lemma 3.1(4) for fixed lists of selection rules. -/
theorem list_frobenius {N a : ℝ}
    (hn : (∑ i, ∑ j, (spherical r).real {t | j ∈ L i t}) ≤ N)
    (ha : 0 < a) (hu : (D:ℝ) ≤ a/4) (hv : N * (D:ℝ)^2 ≤ (a/4)^2) (s : ℝ) :
    let H (i : ι) (t : Direction r) := ∑ j ∈ L i t, (k j).val
    let Y (i : ι) (t : Direction r) := vecMulVec t.val (H i t).ofLp
    let G (x : ι → Direction r) := ∑ i, (Y i (x i) - ∫ t, Y i t ∂spherical r)
    (Measure.pi fun _ : ι => spherical r).real
      {x | a*s ≤ √(((G x)ᵀ * G x).trace)} ≤ exp (1-s) * exp (5/16) := by
  intro H Y G
  let _ := spherical_probability r
  refine sparse_frobenius (spherical r) (Y := Y) (list_rank_measurable k L hm)
    (list_integrable k L hm hl) ?_ (list_support _ L ?_ hn) ha hu hv s
  · intro i t
    unfold Y
    rw [sparse_rank_norm]
    exact list_norm k _ (hl i t)
  · intro i t he
    ext a b
    simp [Y,H,he,vecMulVec_apply]

end CausalEraseGatesRaiseLinearAttentionRecall
