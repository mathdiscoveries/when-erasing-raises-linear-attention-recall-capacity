/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Growth
public import CausalEraseGatesRaiseLinearAttentionRecall.Probability

/-!
# From uniform success probabilities to initial intervals of feasible loads
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


variable {r d : ℕ → ℕ} {b : Bool} {l u : ℕ → ℝ}

theorem capacity_sandwich (dims : ∀ᶠ n in atTop, 2 ≤ r n ∧ 2 ≤ d n)
    (hl : Tendsto l atTop atTop) (hu : Tendsto u atTop atTop)
    (lower : ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun n => sInf {p : ℝ | ∃ m : ℕ, 2 ≤ m ∧
        (m : ℝ) ≤ (1 - δ) * l n ∧ p = supRecall b (r n) (d n) m}) atTop (𝓝 1))
    (upper : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n => sSup {p : ℝ | ∃ m : ℕ, 2 ≤ m ∧
        (1 + δ) * u n ≤ m ∧ p = supRecall b (r n) (d n) m}) atTop (𝓝 0))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, IsGreatest (feasible b (r n) (d n)) (capacity b (r n) (d n)) ∧
      (1 - δ) * l n ≤ (capacity b (r n) (d n) : ℝ) ∧
      (capacity b (r n) (d n) : ℝ) ≤ (1 + δ) * u n := by
  let t := min δ 1 / 2
  have ht : t ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by unfold t; positivity, by unfold t; linarith [min_le_right δ 1]⟩
  have hdt : 0 < δ - t := by unfold t; linarith [min_le_left δ 1]
  filter_upwards [dims, (lower t ht).eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    (upper δ hδ).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    (hu.const_mul_atTop (show 0 < 1 + δ by linarith)).eventually_ge_atTop 2,
    (hl.const_mul_atTop hdt).eventually_ge_atTop 1, hl.eventually_ge_atTop 0]
    with n hn hlo hup hu' hl' h0
  obtain ⟨hg,hcap⟩ := upper_maximum hup hn.1 hn.2 hu'
  have hnn := mul_nonneg (sub_nonneg.mpr ht.2.le) h0
  have hf := lower_feasible hlo hn.1 hn.2 hnn
  have hf' : (⌊(1 - t) * l n⌋₊ : ℝ) ≤ capacity b (r n) (d n) := Nat.cast_le.mpr (hg.2 hf)
  exact ⟨hg, by linarith [Nat.lt_floor_add_one ((1 - t) * l n)], hcap⟩

theorem relative_limit {c : ℕ → ℝ} (hl : Tendsto l atTop atTop)
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      (1 - δ) * l n ≤ c n ∧ c n ≤ (1 + δ) * l n) :
    Tendsto (fun n => c n / l n) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [hl.eventually_gt_atTop 0, h (ε/2) (by positivity)] with n hn hc
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [(le_div_iff₀ hn).mpr hc.1, (div_le_iff₀ hn).mpr hc.2]

theorem optimal_lower {G : ∀ a b m : ℕ, Schedule a b m}
    (dims : ∀ᶠ n in atTop, 2 ≤ r n ∧ 2 ≤ d n)
    (hl : Tendsto l atTop atTop) (hg : ∀ a d m, Admissible b (G a d m))
    (h : Tendsto (fun n => sInf {p : ℝ | ∃ m : ℕ, 2 ≤ m ∧
        (m : ℝ) ≤ l n ∧ p = recallProb (G (r n) (d n) m)}) atTop (𝓝 1)) :
    Tendsto (fun n => sInf {p : ℝ | ∃ m : ℕ, 2 ≤ m ∧
        (m : ℝ) ≤ l n ∧ p = supRecall b (r n) (d n) m}) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [dims, hl.eventually_ge_atTop 2] with n hn hn'
    refine le_csInf ⟨_,2,le_rfl,by simpa using hn',rfl⟩ ?_
    rintro _ ⟨m,hm,hm',rfl⟩
    refine le_trans (csInf_le ⟨0, ?_⟩ ⟨m,hm,hm',rfl⟩) (prob_le_sup hn.1 hn.2 (hg _ _ _))
    rintro _ ⟨k,_,_,rfl⟩
    exact (prob_bounds hn.1 hn.2 _).1
  filter_upwards [dims, hl.eventually_ge_atTop 2] with n hn hn'
  refine le_trans (csInf_le ⟨0, ?_⟩ ⟨2,le_rfl,by simpa using hn',rfl⟩)
    (sup_bounds hn.1 hn.2 b 2).2
  rintro _ ⟨k,_,_,rfl⟩
  exact (sup_bounds hn.1 hn.2 b k).1

/-- Section 5 uses one write-only load in the intersection of the two ranges. -/
theorem refute_ceiling (hd : Tendsto d atTop atTop)
    (dims : ∀ᶠ n in atTop, 2 ≤ r n ∧ 2 ≤ d n)
    (lower : ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun n => sInf {p : ℝ | ∃ m : ℕ, 2 ≤ m ∧
        (m : ℝ) ≤ (1 - δ) * M_write (r n) (d n) ∧ p = supRecall false (r n) (d n) m})
        atTop (𝓝 1))
    (δ : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 0.92) (erase : Bool) :
    Tendsto (fun n => sSup {p : ℝ | ∃ m : ℕ, 2 ≤ m ∧
        (1 + δ) * M_causal (r n) (d n) ≤ m ∧ p = supRecall erase (r n) (d n) m})
        atTop (𝓝 1) := by
  have hg := write_grows hd dims
  have hm : ∀ᶠ n in atTop, ∃ m : ℕ, 2 ≤ m ∧
      (1 + δ) * M_causal (r n) (d n) ≤ m ∧
      (m : ℝ) ≤ (1 - 0.001) * M_write (r n) (d n) := by
    filter_upwards [dims, hg.eventually_ge_atTop 2000] with n hn hw
    obtain ⟨_,_,_,_,_,_,hq,eq,c,_⟩ := scale_comparisons _ _ hn.1 hn.2
    have hp : 0 < M_causal (r n) (d n) := by
      have hr := hn.1
      have hd' := hn.2
      have hpos := log_pos (by norm_num : (1:ℝ) < 2)
      unfold M_causal
      rw [log_mul (by positivity) (by positivity)]
      have := dim_log_pos hr
      have := dim_log_pos hd'
      positivity
    have hgap : (1 + δ) * M_causal (r n) (d n) ≤ 0.999 * M_write (r n) (d n) - 1 := by
      linarith [mul_lt_mul_of_pos_right hδ.2 hp, mul_lt_mul_of_pos_right c hp]
    refine ⟨⌊(1 - 0.001) * M_write (r n) (d n)⌋₊, Nat.le_floor (by push_cast; linarith),
      ?_, Nat.floor_le (by linarith)⟩
    linarith [Nat.lt_floor_add_one ((1 - 0.001) * M_write (r n) (d n))]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (lower 0.001 (by norm_num)) tendsto_const_nhds ?_ ?_
  · filter_upwards [dims, hm] with n hn h
    obtain ⟨m,hm1,hm2,hm3⟩ := h
    refine le_trans (csInf_le ⟨0, ?_⟩ ⟨m,hm1,hm3,rfl⟩)
      ((write_le_sup hn.1 hn.2 erase m).trans (le_csSup ⟨1, ?_⟩ ⟨m,hm1,hm2,rfl⟩))
    · rintro _ ⟨k,_,_,rfl⟩
      exact (sup_bounds hn.1 hn.2 false k).1
    · rintro _ ⟨k,_,_,rfl⟩
      exact (sup_bounds hn.1 hn.2 erase k).2
  filter_upwards [dims, hm] with n hn h
  obtain ⟨m,hm1,hm2,_⟩ := h
  refine csSup_le ⟨_,m,hm1,hm2,rfl⟩ ?_
  rintro _ ⟨k,_,_,rfl⟩
  exact (sup_bounds hn.1 hn.2 erase k).2

end CausalEraseGatesRaiseLinearAttentionRecall
