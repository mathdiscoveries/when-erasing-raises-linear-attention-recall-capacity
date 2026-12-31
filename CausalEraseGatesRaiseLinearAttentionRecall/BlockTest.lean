/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.BlockTail

/-!
# Two nets for the aggregate score of a block assignment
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

theorem block_test [NeZero d] {a : ℝ} (ha : 0 ≤ a) (f : Fin m → Fin l) :
    (Measure.pi fun _ : Fin m => spherical d).real
      {y | ∃ X : A, ‖X‖ ≤ 1 ∧ ∃ v : B, ‖v‖ ≤ 1 ∧
        4*(m*a) < ∑ i, ⟪X (v (f i)),(y i).val⟫_ℝ} ≤
      5^(n*d)*(5^(l*n)*(2*Real.exp (-(m:ℝ)*d*a^2/2))) := by
  let _ := spherical_probability d
  obtain ⟨s,hs,hc⟩ := operator_net (l := n) (r := d)
  obtain ⟨t,ht,hu⟩ := poles_net (l := l) (n := n)
  let Z (X : {X : A // ‖X‖ ≤ 1}) (u : {v : B // ‖v‖ ≤ 1}) :=
    {y : Fin m → Direction d | (m:ℝ)*a < |∑ i, ⟪X.val (u.val (f i)),(y i).val⟫_ℝ|}
  refine (measureReal_mono (s₂ := ⋃ X ∈ s, ⋃ u ∈ t, Z X u) ?_ (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le s _).trans ?_)
  · rintro y ⟨X,hX,v,hv,h⟩
    by_contra hn
    let L : A →ₗ[ℝ] ℝ :=
      { toFun := fun Y => ∑ i, ⟪Y (v (f i)),(y i).val⟫_ℝ
        map_add' := by intros; simp [inner_add_left,Finset.sum_add_distrib]
        map_smul' := by intros; simp [real_inner_smul_left,Finset.mul_sum] }
    refine h.not_ge ((le_abs_self _).trans (operator_transfer L hc ?_ X hX))
    intro Y hY
    let G : B →ₗ[ℝ] ℝ :=
      { toFun := fun u => ∑ i, ⟪Y.val (u (f i)),(y i).val⟫_ℝ
        map_add' := by intros; simp [inner_add_left,Finset.sum_add_distrib]
        map_smul' := by intros; simp [real_inner_smul_left,Finset.mul_sum] }
    refine operator_transfer G hu ?_ v hv
    intro u hU
    rw [show 4*(m*a)/2/2 = m*a by ring]
    exact le_of_not_gt fun hh => hn (Set.mem_iUnion₂.mpr
      ⟨Y,hY,Set.mem_iUnion₂.mpr ⟨u,hU,hh⟩⟩)
  let p := 2*Real.exp (-(m:ℝ)*d*a^2/2)
  have hh (Y : {X : A // ‖X‖ ≤ 1}) (_ : Y ∈ s) :
      (Measure.pi fun _ : Fin m => spherical d).real (⋃ u ∈ t, Z Y u) ≤ 5^(l*n)*p := by
    refine (measureReal_biUnion_finset_le t _).trans
      ((Finset.sum_le_sum (g := fun _ => p) ?_).trans ?_)
    · intro u _
      refine block_tail ha (fun i => Y.val (u.val (f i))) ?_
      intro i
      exact (Y.val.le_opNorm _).trans ((mul_le_mul_of_nonneg_right Y.property
        (norm_nonneg _)).trans (by rw [one_mul]; exact (norm_le_pi_norm u.val _).trans u.property))
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ht (by unfold p; positivity)
  refine (Finset.sum_le_sum hh).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hs (by unfold p; positivity)

end CausalEraseGatesRaiseLinearAttentionRecall
