/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.PairTail
public import CausalEraseGatesRaiseLinearAttentionRecall.Readout
public import CausalEraseGatesRaiseLinearAttentionRecall.Measurable

/-!
# An ordered-pair failure estimate for unit writes
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
variable {r d m : ℕ}

theorem dot_real_inner {q : ℕ} (v w : EuclideanSpace ℝ (Fin q)) :
    dotProduct v w = ⟪v,w⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  simp [dotProduct]

theorem residual_of_defeat (z x : Sample r d m) {i j : Fin m} (hij : i ≠ j) :
    let ω := fun t => if t ∈ ({i,j} : Finset (Fin m)) then z t else x t
    let S := memory (fun _ _ => (0,1)) ω
    dotProduct (ω i).2.val (S.mulVec (ω i).1.val) ≤
      dotProduct (ω j).2.val (S.mulVec (ω i).1.val) →
    |⟪(z i).2.val,(z j).2.val⟫_ℝ| ≤ 0.01 →
    |⟪(z i).1.val,(z j).1.val⟫_ℝ| ≤ 0.01 →
    (∑ t ∈ (Finset.univ.erase i).erase j,
      ⟪(z i).2.val - (z j).2.val,(x t).2.val⟫_ℝ *
      ⟪(z i).1.val,(x t).1.val⟫_ℝ) ≤ -0.98 := by
  intro ω S h hv hk
  have h' := sub_nonpos.mpr h
  unfold S at h'
  rw [gap_expansion ω hij] at h'
  have hi : ω i = z i := by simp [ω]
  have hj : ω j = z j := by simp [ω]
  have he : (∑ t ∈ (Finset.univ.erase i).erase j,
      ⟪(z i).2.val - (z j).2.val,(x t).2.val⟫_ℝ *
      ⟪(z i).1.val,(x t).1.val⟫_ℝ) =
      ∑ t ∈ (Finset.univ.erase i).erase j,
        (dotProduct (ω i).2.val (ω t).2.val - dotProduct (ω j).2.val (ω t).2.val) *
        dotProduct (ω t).1.val (ω i).1.val := by
    apply Finset.sum_congr rfl
    intro t ht
    simp only [Finset.mem_erase] at ht
    have hs : ω t = x t := by simp [ω,ht.1,ht.2.1]
    rw [hi,hj,hs,inner_sub_left,dotProduct_comm (x t).1.val]
    simp only [dot_real_inner]
  rw [he]
  have hb : (0.99:ℝ)*0.99 ≤
      (1 - dotProduct (ω i).2.val (ω j).2.val) *
      (1 - dotProduct (ω j).1.val (ω i).1.val) := by
    rw [hi,hj,dotProduct_comm (z j).1.val,dot_real_inner,dot_real_inner]
    apply mul_le_mul _ _ (by norm_num)
    all_goals linarith [(abs_le.mp hv).2,(abs_le.mp hk).2]
  linarith

/-- Small overlaps keep the conditional error in the residual tail.
Both exceptional cap events are then charged without conditioning. -/
theorem unit_pair [NeZero r] [NeZero d] {i j : Fin m} (hij : i ≠ j)
    {L Q : ℝ} (hL : 0 < L) (hQ : Q = (r:ℝ)*d)
    (hθ : 26 * L^2 / Q ≤ 1/100) (hm : (m : ℝ) ≤ Q / (10*L))
    (hr : 60000*L ≤ r) (hd : 60000*L ≤ d) :
    let g : Schedule r d m := fun _ _ => (0,1)
    (sampleLaw r d m).real {ω | dotProduct (ω i).2.val ((memory g ω).mulVec (ω i).1.val) ≤
      dotProduct (ω j).2.val ((memory g ω).mulVec (ω i).1.val)} ≤ 5 * Real.exp (-2.1*L) := by
  intro g
  let _ := spherical_probability r
  let _ := spherical_probability d
  let _ := sampleLaw_probability r d m
  let μ := sampleLaw r d m
  let D : Set (Sample r d m) :=
    {ω | dotProduct (ω i).2.val ((memory g ω).mulVec (ω i).1.val) ≤
      dotProduct (ω j).2.val ((memory g ω).mulVec (ω i).1.val)}
  let V : Set (Sample r d m) := {ω | (0.01:ℝ) ≤ |⟪(ω i).2.val,(ω j).2.val⟫_ℝ|}
  let K : Set (Sample r d m) := {ω | (0.01:ℝ) ≤ |⟪(ω i).1.val,(ω j).1.val⟫_ℝ|}
  have hg : Admissible false g :=
    fun _ => ⟨measurable_const, fun _ => ⟨⟨le_rfl,zero_le_one⟩,fun _ => rfl⟩⟩
  have hD : MeasurableSet D := measurableSet_le (score_measurable hg i i) (score_measurable hg i j)
  have hV : MeasurableSet V := measurableSet_le measurable_const (by fun_prop)
  have hK : MeasurableSet K := measurableSet_le measurable_const (by fun_prop)
  have hv : μ.real V ≤ 2 * Real.exp (-2.1*L) :=
    (pair_cap Prod.snd measurePreserving_snd hij (by norm_num : (0:ℝ) ≤ 0.01)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num))
  have hk : μ.real K ≤ 2 * Real.exp (-2.1*L) :=
    (pair_cap Prod.fst measurePreserving_fst hij (by norm_num : (0:ℝ) ≤ 0.01)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num))
  let s := (Finset.univ.erase i).erase j
  have hs : (s.card:ℝ) ≤ Q / (10*L) := le_trans
    (by exact_mod_cast (show s.card ≤ m by simpa using Finset.card_le_univ s)) hm
  have he : μ.real (D \ (V ∪ K)) ≤ Real.exp (-2.1*L) := by
    refine section_bound ((spherical d).prod (spherical r)) {i,j}
      (hD.diff (hV.union hK)) (Real.exp_pos _).le ?_
    intro z
    by_cases hy : |⟪(z i).2.val,(z j).2.val⟫_ℝ| ≤ 0.01
    · have hnorm : ‖(z i).2.val - (z j).2.val‖^2 ≤ 2.02 := by
        rw [norm_sub_sq_real,mem_sphere_zero_iff_norm.mp (z i).2.property,
          mem_sphere_zero_iff_norm.mp (z j).2.property]
        linarith [(abs_le.mp hy).1]
      refine le_trans (measureReal_mono ?_) (residual_bound _ (z i).1 s hL hQ hθ hnorm hs)
      intro x hx
      apply residual_of_defeat z x hij hx.1 hy
      have h := mt Or.inr hx.2
      simp [K] at h
      exact h.le
    have hzero : {x : Sample r d m | (fun t => if t ∈ ({i,j} : Finset (Fin m))
        then z t else x t) ∈ D \ (V ∪ K)} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      exact hx.2 (.inl (by simpa [V] using (not_le.mp hy).le))
    rw [hzero,measureReal_empty]
    exact (Real.exp_pos _).le
  have hsub : D ⊆ (D \ (V ∪ K)) ∪ (V ∪ K) :=
    fun _ h => or_iff_not_imp_right.mpr fun h' => ⟨h,h'⟩
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((add_le_add he ((measureReal_union_le _ _).trans (add_le_add hv hk))).trans ?_))
  linarith

end CausalEraseGatesRaiseLinearAttentionRecall
