/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.ChainProbability
public import CausalEraseGatesRaiseLinearAttentionRecall.Epochs
public import CausalEraseGatesRaiseLinearAttentionRecall.BatchLists
public import CausalEraseGatesRaiseLinearAttentionRecall.EpochTypes

/-!
# Finite recall bound for loads above the unit-write cutoff
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real



theorem rounding_budget {u δ : ℝ} (hu : 10 ≤ u) (hδ : δ ∈ Set.Ioc (0:ℝ) (1/2)) :
    0 < ⌈exp (62500*u)⌉₊ ∧ 62500*u ≤ log ⌈exp (62500*u)⌉₊ ∧
    log ⌈exp (62500*u)⌉₊ ≤ 62501*u ∧ 1 ≤ ⌈20/δ⌉₊ ∧
    20 ≤ (⌈20/δ⌉₊:ℝ)*δ ∧ ((⌈20/δ⌉₊+1:ℕ):ℝ)*δ ≤ 22 := by
  have hd := hδ.1
  have he := exp_pos (62500*u)
  have hb := Nat.ceil_pos.mpr he
  refine ⟨hb,(le_log_iff_exp_le (by positivity)).mpr (Nat.le_ceil _),?_,
    Nat.ceil_pos.mpr (by positivity),(div_le_iff₀ hd).mp (Nat.le_ceil _),?_⟩
  · refine (log_le_log (by positivity) (Nat.ceil_lt_add_one he.le).le).trans ?_
    apply log_pair_budget he one_pos
    · rw [log_exp]; linarith
    · rw [log_one]; linarith
  push_cast
  have h := (lt_div_iff₀ hd).mp
    (show (⌈20/δ⌉₊:ℝ)-1 < 20/δ by linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 20/δ)])
  linarith [hδ.2]

set_option maxHeartbeats 1000000 in
theorem repair_probability {r d m D N : ℕ} {Q u c δ ε : ℝ} (erase : Bool)
    (hr : 2 ≤ r) (hd : 2 ≤ d) (hε : ε ∈ Set.Ioo (0:ℝ) 1)
    (hp : (d:ℝ)^ε ≤ r ∧ (r:ℝ) ≤ (d:ℝ)^(1/ε))
    (he : Q = (r:ℝ)*d) (hQ : 1 < Q) (hL : 1 ≤ log Q)
    (hc : c ∈ Set.Ioc (0:ℝ) (1/100)) (hc₁ : c ≤ ε/(1+ε)/10)
    (hc₂ : c ≤ δ/200) (hc₃ : c ≤ (δ/100)^2/2)
    (hδ : δ ∈ Set.Ioc (0:ℝ) (1/2)) (hD : D = ⌈20/δ⌉₊) (hN : 24/δ ≤ N)
    (hu : 10 ≤ u) (hu' : u = c*log Q/1000000) (hs : log (10000*log Q) ≤ u)
    (hD' : log (D+1:ℕ) ≤ u) (ht : exp (-u) ≤ δ/100)
    (hE₁ : ((N+1:ℕ):ℝ)+1 ≤ exp u)
    (hslack : (((N+1:ℕ):ℝ)+2)*(2*exp (-10*u)) ≤ δ/100)
    (hL' : 20*log Q ≤ Q^c) (hE : 2*((N:ℝ)+1) ≤ Q^(c/16))
    (hm : Q/(10*log Q) < m) (hload : (m:ℝ) ≤ (1-δ)*(if erase then M_low else M_write) r d) :
    1-exp (-400*u) ≤ supRecall erase r d m := by
  let _ : NeZero r := ⟨by omega⟩
  let _ : NeZero d := ⟨by omega⟩
  let μ := √(if erase ∧ d < r then max (d:ℝ) ((r:ℝ)/d) else (r:ℝ))
  obtain ⟨hμ,hμ₁,hμ₂,_⟩ := mode_size (μ := μ) hr hd erase rfl
  obtain ⟨_,_,hload',hm₂⟩ := mode_load (μ := μ) hr hd erase rfl hδ.1 hload
  rw [← he] at hm₂
  rw [← he] at hload'
  have hm' : (m:ℝ) ≤ Q := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hμ' : μ^2 ≤ Q := hμ₂.trans (he.symm ▸ (le_mul_of_one_le_right
    (Nat.cast_nonneg r) (by exact_mod_cast (show 1 ≤ d by omega)) : (r:ℝ) ≤ (r:ℝ)*d))
  obtain ⟨he',hr',hd',hμ₀,hδ',hm₁,hm₀,hm₃⟩ := log_budget_data
    (by positivity) (by positivity) hQ he (he.symm ▸ side_powers hr hd hε hp) hc₁ hc₂ hμ hμ₁ hm hm' hu' hs
  obtain ⟨T,n₀,hsum,hz,hend,_,_,hlo,hratio,htotal,_⟩ :=
    repair_partition hQ hδ hμ hμ' hc hL' hm hm' hN hE
  obtain ⟨p,l,hf,hn₀,hn,hap,hl,hpl,hlt⟩ := batch_lists hsum
  obtain ⟨a,ha,hp',hj,hi⟩ := batch_labels p l hf hap hpl
  have hcard (n) (h : n < N+1) : (l n).toFinset.card = T n :=
    (List.toFinset_card_of_nodup (hl n)).trans (hlt n h)
  have hcount : |((p 0).toFinset.card:ℝ)-m| ≤ exp (log Q-62500*u) := by
    rw [List.toFinset_card_of_nodup (hn 0),hn₀]
    have heq : (n₀:ℝ) + ∑ i ∈ Finset.range (N+1), (T i:ℝ) = m := by exact_mod_cast hsum
    have hnon : 0 ≤ ∑ i ∈ Finset.range (N+1), (T i:ℝ) := by positivity
    rw [abs_of_nonpos (by linarith)]
    refine le_trans (by linarith : -((n₀:ℝ)-m) ≤ m*Q^(-c/16)) ?_
    have hq := zero_lt_one.trans hQ
    apply (log_le_iff_le_exp (by positivity)).mp
    rw [log_mul hm₁.ne' (by positivity),log_rpow hq]
    linarith
  subst D
  obtain ⟨hb,hb₁,hb₂,hD₀,hD₁,hD₂⟩ := rounding_budget hu hδ
  have hzero : (m:ℝ)*Q^(-c/8) ≤ ((l 0).toFinset.card:ℝ) := by
    rw [hcard 0 (by omega),hz]; exact Nat.le_ceil _
  obtain ⟨g,hg,hg'⟩ := chain_probability hp' hj hpl hu hd' hr' he'
    (Nat.cast_pos.mp hm₁) hm₃ hm₀ hD₀ hD' hδ hδ' ht hD₁ hμ hload' hQ rfl le_rfl hs hμ₀ hu'
    hr hd rfl (hn 0) hap hl hzero
    (fun n h => by
      rw [hcard n h]
      exact ⟨hlo n (by omega),(Finset.single_le_sum (f := fun i => (T i:ℝ))
        (fun _ _ => by positivity) (Finset.mem_range.mpr h)).trans htotal⟩)
    (fun n h => by rw [hcard n (by omega),hcard (n+1) h]; exact hratio n (by omega))
    hE₁ hslack (by omega) ha hf hi hcount
    (by simpa using (hcard N (by omega)).trans hend)
    (he ▸ hm') hb hb₁ hb₂ hD₂ hc.1.le hc₃ (erase := erase)
  exact hg'.trans (prob_le_sup hr hd hg)

end CausalEraseGatesRaiseLinearAttentionRecall
