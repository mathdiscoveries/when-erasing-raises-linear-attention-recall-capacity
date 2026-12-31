/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Sparse

/-!
# The covering estimate when the key sample grows faster than the key dimension
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real



open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

theorem block_limit {n d m : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) (hd : Tendsto d atTop atTop)
    (hm : Tendsto m atTop atTop)
    (hg : Tendsto (fun i => (m i:ℝ)/d i) atTop atTop)
    (hs : Tendsto (fun i => log ((m i:ℝ)+1)/n i) atTop (𝓝 0))
    {b : ℝ} (hb : 0 < b) :
    ∃ q : ℕ, 0 < q ∧ Tendsto (fun i =>
      (Measure.pi fun _ : Fin (m i) => spherical (d i)).real
      {y | ∃ (f : Fin (m i) → Fin (m i/q+1))
        (X : EuclideanSpace ℝ (Fin (n i)) →L[ℝ] EuclideanSpace ℝ (Fin (d i))),
        ‖X‖ ≤ 1 ∧ ∃ v : Fin (m i/q+1) → EuclideanSpace ℝ (Fin (n i)), ‖v‖ ≤ 1 ∧
        4*(m i*(b*√((n i:ℝ)/d i))) < ∑ j, ⟪X (v (f j)),(y j).val⟫_ℝ})
      atTop (𝓝 0) := by
  obtain ⟨q,hq⟩ := exists_nat_gt (128/b^2)
  have hq' : 0 < q := Nat.cast_pos.mp (lt_trans (by positivity) hq)
  have hp : 128 ≤ (q:ℝ)*b^2 := ((div_lt_iff₀ (by positivity)).mp hq).le
  have hmn : Tendsto (fun i => (m i:ℝ)*n i) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_natCast_atTop_atTop.comp hm)
    filter_upwards [hn.eventually_ge_atTop 1] with i hi
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hi)
  have hdec := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (hmn.atTop_mul_const (show 0 < b^2/4 by positivity))).const_mul 2
  rw [mul_zero] at hdec
  refine ⟨q,hq',tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdec
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_⟩
  filter_upwards [hm.eventually_ge_atTop q,hd.eventually_ge_atTop 1,
    hn.eventually_ge_atTop 1,hg.eventually_ge_atTop (64/b^2),
    hs.eventually (gt_mem_nhds (show 0 < b^2/8 by positivity))] with i hi hdi hni hi' hl
  let _ : NeZero (d i) := ⟨by omega⟩
  let l := m i/q+1
  have h₁ : 4*(d i:ℝ) ≤ m i*b^2/16 := by
    have hh := (div_le_div_iff₀ (by positivity) (by positivity)).mp hi'
    linarith
  have h₂ : 4*(l:ℝ) ≤ m i*b^2/16 := by
    have hh : (l:ℝ)*q ≤ m i+(m i:ℝ) := by
      exact_mod_cast (show l*q ≤ m i + m i by
        unfold l
        rw [Nat.add_mul,one_mul]
        exact Nat.add_le_add (Nat.div_mul_le_self _ _) hi)
    linarith [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) l),
      mul_le_mul_of_nonneg_right hh (sq_nonneg b)]
  have h₃ : log l ≤ n i*b^2/8 := by
    have hh : (l:ℝ) ≤ m i+1 := by exact_mod_cast Nat.add_le_add_right (Nat.div_le_self _ _) 1
    refine (Real.log_le_log (by unfold l; positivity) hh).trans ?_
    change log ((m i:ℝ)+1)/n i < b^2/8 at hl
    linarith [(div_lt_iff₀ (by positivity)).mp hl]
  refine (block_union hb (Nat.succ_pos (m i/q)) h₁ h₂ h₃).trans_eq ?_
  change _ = 2*Real.exp (-((m i:ℝ)*n i*(b^2/4)))
  congr 2
  ring

end CausalEraseGatesRaiseLinearAttentionRecall
