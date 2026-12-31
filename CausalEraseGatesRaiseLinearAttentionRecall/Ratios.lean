/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Growth

/-!
# Logarithmic limits, including sequences crossing either boundary
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


theorem ratio_penalties {r d : ℕ} (hr : 2 ≤ r) (hd : 2 ≤ d) :
    let x := log r / log d
    M_low r d / M_write r d = (3*x+2) / (2*(x+1) + max (min x 1) (x-1)) ∧
    M_up r d / M_write r d = (3*x+2) / (2*(x+1) + min x 1) := by
  have a := dim_log_pos hr
  have b := dim_log_pos hd
  have q : 0 < (r : ℝ) * d := by positivity
  have hm : min (log r / log d) 1 = min (log r) (log d) / log d := by
    rw [← min_div_div_right b.le, div_self b.ne']
  have hm' : max (min (log r / log d) 1) (log r / log d - 1) =
      max (min (log r) (log d)) (log r - log d) / log d := by
    rw [hm, ← max_div_div_right b.le, sub_div, div_self b.ne']
  dsimp only
  rw [hm', hm, (penalties hr hd).1, (penalties hr hd).2.1, (penalties hr hd).2.2]
  have e (t : ℝ) :
      ((r : ℝ) * d / (2 * (log r + log d) + t)) /
        ((r : ℝ) * d / (3 * log r + 2 * log d)) =
      (3 * (log r / log d) + 2) / (2 * (log r / log d + 1) + t / log d) := by
    rw [show 3 * (log r / log d) + 2 = (3 * log r + 2 * log d) / log d by field_simp,
        show 2 * (log r / log d + 1) + t / log d =
          (2 * (log r + log d) + t) / log d by field_simp]
    rw [div_div_div_cancel_right₀ b.ne', div_div_div_cancel_left' _ _ q.ne']
  exact ⟨e _,e _⟩

theorem scale_limits {r d : ℕ → ℕ} (dims : ∀ᶠ n in atTop, 2 ≤ r n ∧ 2 ≤ d n)
    {ρ : ℝ} (hp : 0 < ρ)
    (h : Tendsto (fun n => log (r n) / log (d n)) atTop (𝓝 ρ)) :
    Tendsto (fun n => M_low (r n) (d n) / M_write (r n) (d n)) atTop
      (𝓝 ((3*ρ+2) / (2*(ρ+1) + max (min ρ 1) (ρ-1)))) ∧
    Tendsto (fun n => M_up (r n) (d n) / M_write (r n) (d n)) atTop
      (𝓝 ((3*ρ+2) / (2*(ρ+1) + min ρ 1))) := by
  have num := (h.const_mul 3).add_const 2
  have base := (h.add_const 1).const_mul 2
  have small := h.min (tendsto_const_nhds (x := (1 : ℝ)))
  have big := small.max (h.sub_const 1)
  constructor
  · refine (num.div (base.add big) (by positivity)).congr' ?_
    filter_upwards [dims] with n hn
    exact (ratio_penalties hn.1 hn.2).1.symm
  · refine (num.div (base.add small) (by positivity)).congr' ?_
    filter_upwards [dims] with n hn
    exact (ratio_penalties hn.1 hn.2).2.symm

/-- The slack on both sides can be chosen after the test points are fixed. -/
theorem eventual_interval {a b w c : ℕ → ℝ} {A B : ℝ}
    (hw : ∀ᶠ n in atTop, 0 < w n)
    (ha : Tendsto (fun n => a n / w n) atTop (𝓝 A))
    (hb : Tendsto (fun n => b n / w n) atTop (𝓝 B))
    (hc : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, (1-δ)*a n ≤ c n ∧ c n ≤ (1+δ)*b n) :
    (∀ x < A, ∀ᶠ n in atTop, x < c n / w n) ∧
    (∀ x > B, ∀ᶠ n in atTop, c n / w n < x) := by
  constructor
  · intro x hx
    have h : Tendsto (fun t : ℝ => (1-t)*A) (𝓝[>] 0) (𝓝 A) := by
      simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id :
          Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0))).mul_const A
    obtain ⟨δ,hd,hδ⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and (h.eventually (lt_mem_nhds hx))).exists
    filter_upwards [hw, hc δ hd, (ha.const_mul (1-δ)).eventually (lt_mem_nhds hδ)]
      with n hn hcn hxn
    rw [← mul_div_assoc] at hxn
    exact hxn.trans_le (div_le_div_of_nonneg_right hcn.1 hn.le)
  · intro x hx
    have h : Tendsto (fun t : ℝ => (1+t)*B) (𝓝[>] 0) (𝓝 B) := by
      simpa using ((tendsto_const_nhds (x := (1:ℝ))).add
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id :
          Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0))).mul_const B
    obtain ⟨δ,hd,hδ⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and (h.eventually (gt_mem_nhds hx))).exists
    filter_upwards [hw, hc δ hd, (hb.const_mul (1+δ)).eventually (gt_mem_nhds hδ)]
      with n hn hcn hxn
    rw [← mul_div_assoc] at hxn
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right hcn.2 hn.le) hxn

theorem ratio_bounds {r d : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    (dims : ∀ᶠ n in atTop, 2 ≤ r n ∧ 2 ≤ d n)
    (w : Tendsto (fun n => (capacity false (r n) (d n) : ℝ) / M_write (r n) (d n))
      atTop (𝓝 1))
    (c : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      (1 - δ) * M_low (r n) (d n) ≤ (capacity true (r n) (d n) : ℝ) ∧
      (capacity true (r n) (d n) : ℝ) ≤ (1 + δ) * M_up (r n) (d n))
    {ρ : ℝ} (hp : 0 < ρ)
    (h : Tendsto (fun n => log (r n) / log (d n)) atTop (𝓝 ρ)) :
    let f := fun n => (capacity true (r n) (d n) : ℝ) / capacity false (r n) (d n)
    (∀ x < (3*ρ+2) / (2*(ρ+1) + max (min ρ 1) (ρ-1)), ∀ᶠ n in atTop, x < f n) ∧
    (∀ x > (3*ρ+2) / (2*(ρ+1) + min ρ 1), ∀ᶠ n in atTop, f n < x) := by
  have hw := (write_grows hd dims).eventually_gt_atTop 0
  have hw' : ∀ᶠ n in atTop, 0 < (capacity false (r n) (d n) : ℝ) := by
    filter_upwards [hw, w.eventually (lt_mem_nhds zero_lt_one)] with n hn h'
    exact (div_pos_iff_of_pos_right hn).mp h'
  have transfer (a : ℕ → ℝ) (A : ℝ)
      (ha : Tendsto (fun n => a n / M_write (r n) (d n)) atTop (𝓝 A)) :
      Tendsto (fun n => a n / capacity false (r n) (d n)) atTop (𝓝 A) := by
    have h' := ha.div w one_ne_zero
    rw [div_one] at h'
    refine h'.congr' ?_
    filter_upwards [hw] with n hn
    exact div_div_div_cancel_right₀ hn.ne' _ _
  obtain ⟨hl,hu⟩ := scale_limits dims hp h
  exact eventual_interval hw' (transfer _ _ hl) (transfer _ _ hu) c

theorem bound_cluster {f : ℕ → ℝ} {A B L : ℝ}
    (bounds : (∀ x < A, ∀ᶠ n in atTop, x < f n) ∧
      (∀ x > B, ∀ᶠ n in atTop, f n < x))
    (h : MapClusterPt L atTop f) : A ≤ L ∧ L ≤ B := by
  constructor
  · by_contra! hl
    obtain ⟨x,hx,hx'⟩ := exists_between hl
    obtain ⟨_,a,b⟩ := ((h.frequently (gt_mem_nhds hx)).and_eventually (bounds.1 _ hx')).exists
    exact a.not_ge b.le
  · by_contra! hl
    obtain ⟨x,hx,hx'⟩ := exists_between hl
    obtain ⟨_,a,b⟩ := ((h.frequently (lt_mem_nhds hx')).and_eventually (bounds.2 _ hx)).exists
    exact a.not_ge b.le

end CausalEraseGatesRaiseLinearAttentionRecall
