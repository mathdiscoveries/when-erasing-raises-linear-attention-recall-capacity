/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.ListIncrements
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Centered repair matrix and its joint measurability
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
variable {ι : Type} [Fintype ι] {r d m : ℕ}

/-- A centered list sum on the batch indexed by ι. In each subtracted
integral only the value of that rule varies. -/
@[expose] noncomputable def listCorrection (k : Fin m → Direction d)
    (L : ι → Direction r → Finset (Fin m)) (x : ι → Direction r) :
    Matrix (Fin r) (Fin d) ℝ :=
  let Y (i : ι) (t : Direction r) := vecMulVec t.val (∑ j ∈ L i t, (k j).val).ofLp
  ∑ i, (Y i (x i) - ∫ t, Y i t ∂spherical r)

variable {α : Type} [MeasurableSpace α]
  {k : α → Fin m → Direction d} {L : α → ι → Direction r → Finset (Fin m)}
  (hk : ∀ j, Measurable (fun u => k u j))
  (hL : ∀ i j, MeasurableSet {p : α × Direction r | j ∈ L p.1 i p.2})

omit [Fintype ι] in
include hk hL in
theorem correction_summand_measurable (i : ι) :
    Measurable (fun p : α × Direction r =>
      vecMulVec p.2.val (∑ j ∈ L p.1 i p.2, (k p.1 j).val).ofLp) := by
  have hc : Continuous (fun p : Direction r × EuclideanSpace ℝ (Fin d) =>
      vecMulVec p.1.val p.2.ofLp) := by
    apply continuous_matrix
    intro a b
    simp only [vecMulVec_apply]
    fun_prop
  refine hc.measurable.comp (measurable_snd.prodMk
    (g := fun p => ∑ j ∈ L p.1 i p.2, (k p.1 j).val) ?_)
  have eq (p : α × Direction r) : (∑ j ∈ L p.1 i p.2, (k p.1 j).val) =
      ∑ j, ({p : α × Direction r | j ∈ L p.1 i p.2}).indicator
        (fun p => (k p.1 j).val) p := by simp [Set.indicator]
  simp_rw [eq]
  exact Finset.measurable_fun_sum _ fun j _ =>
    (measurable_subtype_coe.comp ((hk j).comp measurable_fst)).indicator (hL i j)

include hk hL in
theorem correction_measurable [NeZero r] {x : α → ι → Direction r}
    (hx : ∀ i, Measurable (fun u => x u i)) :
    Measurable (fun u => listCorrection (k u) (L u) (x u)) := by
  let _ := spherical_probability r
  unfold listCorrection
  dsimp only
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  have him := correction_summand_measurable hk hL i
  exact (him.comp (measurable_id.prodMk (hx i))).sub
    (him.stronglyMeasurable.integral_prod_right' (ν := spherical r)).measurable
end CausalEraseGatesRaiseLinearAttentionRecall
