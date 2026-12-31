/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.CovarianceFixed
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Volumetric nets for bounded families in real normed spaces
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Metric
variable {q : ℕ} {θ : ℝ}

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem ball_packing (f : ι → E) {R : ℝ} (hR : 0 < R) (hf : ∀ i, ‖f i‖ ≤ R)
    (hθ : 0 < θ) (s : Finset ι)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → θ < dist (f i) (f j)) :
    (s.card : ℝ) ≤ ((R+θ/2)/(θ/2))^(Module.finrank ℝ E) := by
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  let _ : ProperSpace E := FiniteDimensional.proper ℝ E
  let μ := (Measure.addHaar : Measure E)
  let B (i : ι) := ball (f i) (θ/2)
  have hd : Set.PairwiseDisjoint (↑s) B := by
    intro i hi j hj hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hx' := mem_ball.mp hx
    have hy' := mem_ball.mp hy
    rw [dist_comm] at hx'
    linarith [hs i hi j hj hij,dist_triangle (f i) x (f j)]
  have hsub : (⋃ i ∈ s, B i) ⊆ ball 0 (R+θ/2) := by
    refine Set.iUnion₂_subset fun i _ x hx => mem_ball.mpr ?_
    have hh := dist_triangle x (f i) 0
    rw [dist_zero_right (f i)] at hh
    linarith [mem_ball.mp hx,hf i]
  have hvol (x : E) {r : ℝ} (hr : 0 < r) :
      μ.real (ball x r) = r^(Module.finrank ℝ E) * μ.real (ball 0 1) := by
    rw [measureReal_def,μ.addHaar_ball_of_pos _ hr,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),measureReal_def]
  have h := measureReal_mono (μ := μ) hsub measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_ball)
    (fun _ _ => measure_ball_lt_top.ne),hvol _ (by positivity)] at h
  unfold B at h
  simp_rw [hvol _ (show 0 < θ/2 by positivity)] at h
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc] at h
  have hp : 0 < μ.real (ball 0 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ _ zero_lt_one).ne' measure_ball_lt_top.ne
  rw [div_pow,le_div_iff₀ (by positivity)]
  exact le_of_mul_le_mul_right h hp

theorem ball_net (f : ι → E) {R : ℝ} (hR : 0 < R) (hf : ∀ i, ‖f i‖ ≤ R)
    (hθ : 0 < θ) :
    ∃ s : Finset ι, (s.card : ℝ) ≤ ((R+θ/2)/(θ/2))^(Module.finrank ℝ E) ∧
      ∀ x : ι, ∃ u ∈ s, dist (f x) (f u) ≤ θ := by
  classical
  let P (s : Finset ι) := ∀ i ∈ s, ∀ j ∈ s, i ≠ j → θ < dist (f i) (f j)
  let S := {n : ℕ | ∃ s : Finset ι, P s ∧ n = s.card}
  have hn : S.Nonempty := ⟨0,∅,by simp [P],rfl⟩
  have hb : BddAbove S := by
    refine ⟨⌈((R+θ/2)/(θ/2))^(Module.finrank ℝ E)⌉₊,?_⟩
    rintro _ ⟨s,hs,rfl⟩
    exact_mod_cast (ball_packing f hR hf hθ s hs).trans (Nat.le_ceil _)
  obtain ⟨s,hs,he⟩ := Nat.sSup_mem hn hb
  refine ⟨s,ball_packing f hR hf hθ s hs,fun x => ?_⟩
  by_contra! hx
  have hxs : x ∉ s := fun h => by simpa using (hθ.trans (hx x h))
  have hi : P (insert x s) := by
    intro i hi j hj hij
    rcases Finset.mem_insert.mp hi with hi₁ | hi₂ <;>
      rcases Finset.mem_insert.mp hj with hj₁ | hj₂
    · exact (hij (hi₁.trans hj₁.symm)).elim
    · subst i
      exact hx j hj₂
    · subst j
      rw [dist_comm]
      exact hx i hi₂
    · exact hs i hi₂ j hj₂ hij
  have h := le_csSup hb (show (insert x s).card ∈ S from ⟨_,hi,rfl⟩)
  rw [Finset.card_insert_of_notMem hxs,he] at h
  omega

theorem sphere_net (q : ℕ) (hθ : 0 < θ) :
    ∃ s : Finset (Direction q), (s.card : ℝ) ≤ ((1+θ/2)/(θ/2))^q ∧
      ∀ x : Direction q, ∃ u ∈ s, dist x.val u.val ≤ θ := by
  simpa using ball_net (fun i : Direction q => i.val) one_pos
    (fun i => (mem_sphere_zero_iff_norm.mp i.property).le) hθ

end CausalEraseGatesRaiseLinearAttentionRecall
