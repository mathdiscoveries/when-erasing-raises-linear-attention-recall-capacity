/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.EpochBounds
public import CausalEraseGatesRaiseLinearAttentionRecall.Interpolation

/-!
# A rounded time partition with a vanishing repair fraction
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


variable {Q δ c μ : ℝ} {m N : ℕ}

/-- Section 3.1, display (3.3), indexed by 0 through N with N at least 24/δ.
The explicit smallness conditions concern Q alone once δ, c and N are fixed. -/
theorem repair_partition (hQ : 1 < Q) (hδ : δ ∈ Set.Ioc (0:ℝ) (1/2))
    (hμ : 1 < μ) (hu : μ^2 ≤ Q) (hc : c ∈ Set.Ioc (0:ℝ) (1/100))
    (hL : 20*log Q ≤ Q^c) (hm : Q/(10*log Q) < m) (hm' : (m:ℝ) ≤ Q)
    (hN : 24/δ ≤ N) (hE : 2*((N:ℝ)+1) ≤ Q^(c/16)) :
    ∃ (T : ℕ → ℕ) (n₀ : ℕ),
      n₀ + ∑ i ∈ Finset.range (N+1), T i = m ∧
      T 0 = ⌈(m:ℝ)*Q^(-c/8)⌉₊ ∧ T N = ⌈μ*Q^(δ/6)⌉₊ ∧
      (∀ i, T i = ⌈(T 0:ℝ)^(1-(i:ℝ)/N) * (T N:ℝ)^((i:ℝ)/N)⌉₊) ∧
      Antitone T ∧ (∀ i, i ≤ N → μ*Q^(δ/6) ≤ (T i:ℝ)) ∧
      (∀ i, i < N → (T i:ℝ) ≤ 2*Q^(δ/24)*T (i+1)) ∧
      (∑ i ∈ Finset.range (N+1), (T i:ℝ)) ≤ m*Q^(-c/16) ∧
      Q^((1:ℝ)/3) ≤ (T 0:ℝ)/T N ∧ (T 0:ℝ)/T N ≤ Q := by
  have hq : 0 < Q := by linarith
  let A := ⌈(m:ℝ)*Q^(-c/8)⌉₊
  let B := ⌈μ*Q^(δ/6)⌉₊
  obtain ⟨hl,ha,hb⟩ := first_epoch hQ hc.1 hL hm hm'
  obtain ⟨hB,he⟩ := last_epoch hQ hδ hμ hu hc.2
  have h1 : 1 ≤ (B:ℝ) := by exact_mod_cast hB
  have h2 : Q^((1:ℝ)/3)*B ≤ (A:ℝ) := he.trans (hl.trans (Nat.le_ceil _))
  have hab : B ≤ A := by
    have hh := (le_mul_of_one_le_left (Nat.cast_nonneg B)
      (one_le_rpow hQ.le (by norm_num : (0:ℝ) ≤ 1/3))).trans h2
    exact_mod_cast hh
  obtain ⟨T,ht0,htN,ht,ha',_,hs⟩ := rounded_epochs hQ.le hδ.1 hN hB hab ha
  have hef : (∑ i ∈ Finset.range (N+1), (T i:ℝ)) ≤ m*Q^(-c/16) := by
    calc
      _ ≤ ∑ _i ∈ Finset.range (N+1), 2*(m:ℝ)*Q^(-c/8) := by
        refine Finset.sum_le_sum fun i _ => le_trans ?_ (hb (by linarith [hc.2]))
        change (T i:ℝ) ≤ A
        rw [← ht0]
        exact_mod_cast ha' (Nat.zero_le i)
      _ = 2*((N:ℝ)+1)*(m*Q^(-c/8)) := by simp; ring
      _ ≤ Q^(c/16)*(m*Q^(-c/8)) := mul_le_mul_of_nonneg_right hE (by positivity)
      _ = _ := by rw [mul_left_comm,← rpow_add hq, show c/16 + -c/8 = -c/16 by ring]
  have hh : ∑ i ∈ Finset.range (N+1), T i ≤ m := by
    have H := hef.trans (mul_le_of_le_one_right (Nat.cast_nonneg m)
      (rpow_le_one_of_one_le_of_nonpos hQ.le (by linarith [hc.1])))
    exact_mod_cast H
  refine ⟨T,_,Nat.sub_add_cancel hh,ht0,htN,?_,ha',?_,hs,hef,?_⟩
  · rw [ht0,htN]
    exact ht
  · intro i hi
    apply le_trans (Nat.le_ceil _)
    rw [← htN]
    exact_mod_cast ha' hi
  rw [ht0,htN]
  exact ⟨(le_div_iff₀ (by linarith : 0 < (B:ℝ))).mpr h2,(div_le_self (by positivity) h1).trans ha⟩

end CausalEraseGatesRaiseLinearAttentionRecall
