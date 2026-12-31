/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Capacity
public import CausalEraseGatesRaiseLinearAttentionRecall.Separation

/-!
# Assembly of the corollaries using the two uniform probability thresholds
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


theorem from_thresholds
    (ε : ℝ) (hε : ε ∈ Set.Ioo 0 1)
    (r d : ℕ → ℕ) (hd_inf : Tendsto d atTop atTop)
    (hpoly : ∀ n, (d n : ℝ) ^ ε ≤ (r n : ℝ) ∧ (r n : ℝ) ≤ (d n : ℝ) ^ (1 / ε))
    (wl : ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun n => sInf {p : ℝ | ∃ m : ℕ, 2 ≤ m ∧
        (m : ℝ) ≤ (1 - δ) * M_write (r n) (d n) ∧ p = supRecall false (r n) (d n) m})
        atTop (𝓝 1))
    (wu : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n => sSup {p : ℝ | ∃ m : ℕ, 2 ≤ m ∧
        (1 + δ) * M_write (r n) (d n) ≤ m ∧ p = supRecall false (r n) (d n) m})
        atTop (𝓝 0))
    (el : ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun n => sInf {p : ℝ | ∃ m : ℕ, 2 ≤ m ∧
        (m : ℝ) ≤ (1 - δ) * M_low (r n) (d n) ∧ p = supRecall true (r n) (d n) m})
        atTop (𝓝 1))
    (eu : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n => sSup {p : ℝ | ∃ m : ℕ, 2 ≤ m ∧
        (1 + δ) * M_up (r n) (d n) ≤ m ∧ p = supRecall true (r n) (d n) m})
        atTop (𝓝 0)) :
    Tendsto (fun n => Real.log ((r n : ℝ) * d n) / (min (r n) (d n) : ℕ)) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, ∀ erase : Bool, IsGreatest (feasible erase (r n) (d n))
      (capacity erase (r n) (d n))) ∧
    Tendsto (fun n => (capacity false (r n) (d n) : ℝ) / M_write (r n) (d n)) atTop (𝓝 1) ∧
    (∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      (1 - δ) * M_low (r n) (d n) ≤ (capacity true (r n) (d n) : ℝ) ∧
      (capacity true (r n) (d n) : ℝ) ≤ (1 + δ) * M_up (r n) (d n)) ∧
    ((∀ᶠ n in atTop, r n ≤ d n ^ 2) →
      Tendsto (fun n => (capacity true (r n) (d n) : ℝ) / M_up (r n) (d n))
        atTop (𝓝 1)) := by
  have dims := growing_dims hε hd_inf hpoly
  have hw := write_grows hd_inf dims
  have hl := low_grows hd_inf dims
  have hu : Tendsto (fun n => M_up (r n) (d n)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ hl
    filter_upwards [dims] with n hn
    exact (scale_comparisons _ _ hn.1 hn.2).2.1
  have W := capacity_sandwich dims hw hw wl wu
  have E := capacity_sandwich dims hl hu el eu
  refine ⟨log_side_limit hε hd_inf hpoly, ?_, relative_limit hw ?_, ?_, ?_⟩
  · filter_upwards [W 1 one_pos, E 1 one_pos] with n hn hn' erase
    cases erase
    · exact hn.1
    · exact hn'.1
  · exact fun δ hδ => (W δ hδ).mono fun _ h => h.2
  · exact fun δ hδ => (E δ hδ).mono fun _ h => h.2
  · intro hs
    apply relative_limit hu
    intro δ hδ
    filter_upwards [E δ hδ, dims, hs] with n he hn hn'
    rw [(scale_comparisons _ _ hn.1 hn.2).2.2.1 hn'] at he
    exact he.2

end CausalEraseGatesRaiseLinearAttentionRecall
