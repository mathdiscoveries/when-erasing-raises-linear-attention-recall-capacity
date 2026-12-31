/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Converse
public import CausalEraseGatesRaiseLinearAttentionRecall.Capacity
public import CausalEraseGatesRaiseLinearAttentionRecall.Small

/-!
# Existence and bounds for half-probability capacities
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


theorem eventual_maxima {ε : ℝ} {r d : ℕ → ℕ}
    (hε : ε ∈ Set.Ioo 0 1) (hd : Tendsto d atTop atTop)
    (hp : ∀ n, (d n:ℝ)^ε ≤ r n ∧ (r n:ℝ) ≤ (d n:ℝ)^(1/ε))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ b : Bool,
      IsGreatest (feasible b (r n) (d n)) (capacity b (r n) (d n)) ∧
      ⌊(r n:ℝ)*d n/(10*log ((r n:ℝ)*d n))⌋₊ ≤ capacity b (r n) (d n) ∧
      (capacity b (r n) (d n):ℝ) ≤ (1+δ)*(if b then M_up else M_write) (r n) (d n) := by
  have dims := growing_dims hε hd hp
  let Q (n : ℕ) := (r n:ℝ)*d n
  have hB : Tendsto (fun n => Q n / (10*log (Q n))) atTop atTop := by
    refine ((baseline_grows hd dims).const_mul_atTop (by norm_num : (0:ℝ) < 3/10)).congr' ?_
    filter_upwards with n
    change 3/10 * (Q n / (3*log (Q n))) = _
    rw [div_mul_eq_div_div,div_mul_eq_div_div]
    ring
  have hlo := optimal_lower (b := false) dims hB
    (G := fun _ _ _ _ _ => (0,1))
    (fun _ _ _ _ => ⟨measurable_const,fun _ => ⟨⟨le_rfl,zero_le_one⟩,fun _ => rfl⟩⟩)
    (small_load_uniform hε hd hp)
  have hu (b : Bool) := (upper_limit hε hd hp b δ hδ).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [dims,hB.eventually_ge_atTop 0,
    hlo.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),hu false,hu true,
    ((write_grows hd dims).const_mul_atTop (show 0 < 1+δ by linarith)).eventually_ge_atTop 2]
    with n hn hx hl hw he h2 b
  have hf := lower_feasible hl hn.1 hn.2 hx
  have hs := scale_comparisons _ _ hn.1 hn.2
  have hmax : IsGreatest (feasible b (r n) (d n)) (capacity b (r n) (d n)) ∧
      (capacity b (r n) (d n):ℝ) ≤ (1+δ)*(if b then M_up else M_write) (r n) (d n) := by
    cases b
    · exact upper_maximum hw hn.1 hn.2 h2
    · exact upper_maximum he hn.1 hn.2 (h2.trans (mul_le_mul_of_nonneg_left
        (hs.1.trans hs.2.1) (by positivity)))
  refine ⟨hmax.1,hmax.1.2 ?_,hmax.2⟩
  intro m hm h
  obtain ⟨g,hg,p⟩ := hf m hm h
  exact ⟨g,write_allowed hg b,p⟩

end CausalEraseGatesRaiseLinearAttentionRecall
