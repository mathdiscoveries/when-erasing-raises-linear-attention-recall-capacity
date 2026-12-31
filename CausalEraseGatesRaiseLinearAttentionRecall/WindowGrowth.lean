/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.WindowSizes
public import CausalEraseGatesRaiseLinearAttentionRecall.Small

/-!
# Window size inequalities along polynomial aspect ratios
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


variable {ε δ k σ : ℝ} {r d m w : ℕ → ℕ} {B L Q : ℕ → ℝ}

theorem window_growth
    (hε : ε ∈ Set.Ioo 0 1) (hd : Tendsto d atTop atTop)
    (hp : ∀ i, (d i:ℝ)^ε ≤ r i ∧ (r i:ℝ) ≤ (d i:ℝ)^(1/ε))
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hk : k = ε/(1+ε)) (hσ : 0 < σ)
    (hQ : ∀ i, Q i = (r i:ℝ)*d i) (hL : ∀ i, L i = log (Q i))
    (erase : Bool) (hB : ∀ i, B i = log ((if erase then min (r i) (d i) else r i : ℕ):ℝ))
    (hm : ∀ i, m i = ⌊(1+δ/2)*(if erase then M_up else M_write) (r i) (d i)⌋₊)
    (hw : ∀ i, w i = ⌊Real.exp ((1/2-δ/16)*B i)⌋₊) :
    ∀ᶠ i in atTop, 0 < m i ∧ 0 < w i ∧ k*L i ≤ B i ∧
      Q i/(3*L i) ≤ m i ∧ (m i:ℝ) ≤ Q i/L i ∧
      Q i/m i ≤ 3*L i ∧ (1+δ/3)*(Q i/m i) ≤ 2*L i+B i ∧
      (1/2-δ/16)*B i-σ*L i ≤ log (w i) ∧ L i-σ*L i ≤ log (m i) := by
  have dims := growing_dims hε hd hp
  have hq : Tendsto Q atTop atTop := by
    simp_rw [show Q = fun i => (r i:ℝ)*d i from funext hQ]
    exact sample_size_grows hd dims
  have hl : Tendsto L atTop atTop := (tendsto_log_atTop.comp hq).congr
    (fun i => (hL i).symm)
  have hsmall := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (hl.const_mul_atTop (show (0:ℝ) < 3 by norm_num))
  filter_upwards [dims,hq.eventually_gt_atTop 1, (baseline_grows hd dims).eventually_ge_atTop (6/δ),
    (hl.const_mul_atTop hσ).eventually_ge_atTop (log 2),
    hsmall.eventually (gt_mem_nhds (by positivity : 0 < σ/3))] with i hi hq' h₁ h₂ h₃
  obtain ⟨hr,hd'⟩ := hi
  have hl' : 0 < L i := by rw [hL]; exact log_pos hq'
  have ht : log (3*L i) ≤ σ*L i := by
    change log (3*L i)/(3*L i) < σ/3 at h₃
    rw [div_lt_iff₀ (by positivity)] at h₃
    linarith
  have hn : (Q i)^k ≤ ((if erase then min (r i) (d i) else r i : ℕ):ℝ) := by
    rw [hQ,hk]
    apply (side_powers hr hd' hε (hp i)).trans
    split <;> simp
  have hb : k*L i ≤ B i := by
    have hh := log_le_log (Real.rpow_pos_of_pos (by linarith) _) hn
    rw [log_rpow (by linarith),← hL,← hB] at hh
    exact hh
  have hb' : B i ≤ L i := by
    rw [hB,hL,hQ]
    have he : ((if erase then min (r i) (d i) else r i : ℕ):ℝ) ≤ r i := by split <;> simp
    refine log_le_log (by split <;> positivity) (he.trans ?_)
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast (show 1 ≤ d i by omega))
  have hk' : 0 < k := by rw [hk]; have := hε.1; positivity
  have hb₀ : 0 ≤ B i := (by positivity : 0 ≤ k*L i).trans hb
  have hm' : m i = ⌊(1+δ/2)*(Q i/(2*log (Q i)+B i))⌋₊ := by
    rw [hm,hQ,hB]
    cases erase <;> rfl
  rw [hL] at hb' ht h₂ ⊢
  rw [← hQ] at h₁
  obtain ⟨he,hg,hu,hx,hc⟩ := old_size hq' hδ hδ' hb₀ hb' h₁ hm'
  obtain ⟨hw',hw'',hm''⟩ := log_cutoffs hq' hδ' hb₀ hg (hw i) ht h₂
  rw [hL] at hb
  exact ⟨he,hw',hb,hg,hu,hx,hc,hw'',hm''⟩

end CausalEraseGatesRaiseLinearAttentionRecall
