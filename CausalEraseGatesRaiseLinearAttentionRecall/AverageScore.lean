/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.MatrixEnergy

/-!
# Selecting a score below the comparison level in (4.4)
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


variable {m : ℕ} {A b η G : ℝ} {s : Finset (Fin m)} {β e : Fin m → ℝ}

theorem score_average (hm : 0 < m) (hs : s.Nonempty)
    (hA : 0 ≤ A) (hb : 0 ≤ b)
    (he : (1-η)*m*G^2 ≤ ∑ i ∈ s, e i)
    (hβ : ∑ i ∈ s, (β i)^2 ≤ (A*(1-η)-b)*G^2) :
    ∃ i ∈ s, (max (β i) 0)^2 ≤ A*e i/m-b*G^2/m := by
  by_contra! hn
  have hh : ∑ i ∈ s, (A*e i/m-b*G^2/m) < ∑ i ∈ s, (β i)^2 := by
    refine Finset.sum_lt_sum_of_nonempty hs fun i hi => (hn i hi).trans_le ?_
    rcases le_total (β i) 0 with h|h
    · rw [max_eq_right h,zero_pow (by decide)]; exact sq_nonneg _
    · rw [max_eq_left h]
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.sum_div,
    ← Finset.mul_sum] at hh
  have hc : (s.card:ℝ) ≤ m := by exact_mod_cast s.card_le_univ.trans_eq (Fintype.card_fin _)
  have hb' : (s.card:ℝ)*(b*G^2/m) ≤ b*G^2 :=
    (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ b*G^2/m)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  have ha : A*(1-η)*G^2 ≤ A*(∑ i ∈ s, e i)/m :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he hA)
      (Nat.cast_nonneg m)).trans' (by field_simp; exact le_of_eq (by ring))
  linarith

theorem score_many {a F H : ℝ} (hm : 0 < m) (hs : s.Nonempty)
    (hη : 0 < η) (hu : η ≤ 1/12) (hf : 0 ≤ F)
    (hg : 0 ≤ G) (hl : √a*F ≤ G) (hk : H ≤ η/8) (hk' : H ≤ η*√a/8)
    (he : (1-η)*m*G^2 ≤ ∑ i ∈ s, e i)
    (hβ : √(∑ i ∈ s, (β i)^2) ≤ max (√a*F) (G*√(1+H)+F*H)) :
    ∃ i ∈ s, (max (β i) 0)^2 ≤ (1+3*η)*e i/m-η*G^2/m := by
  refine score_average hm hs (by positivity) hη.le he ?_
  have ht : √(1+H) ≤ 1+η/16 :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [sq_nonneg η]⟩
  have hr : √(∑ i ∈ s, (β i)^2) ≤ G*(1+3*η/16) := by
    refine hβ.trans (max_le (hl.trans (le_mul_of_one_le_right hg (by linarith))) ?_)
    linarith [mul_le_mul_of_nonneg_left ht hg,mul_le_mul_of_nonneg_left hk' hf,
      mul_le_mul_of_nonneg_left hl hη.le]
  have hb := pow_le_pow_left₀ (Real.sqrt_nonneg _) hr 2
  rw [Real.sq_sqrt (by positivity),mul_pow,mul_comm] at hb
  refine hb.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  nlinarith

theorem score_few {a F H : ℝ} (hm : 0 < m) (hs : s.Nonempty)
    (ha : 0 < a) (hu : η ≤ 1/12) (hf : 0 ≤ F)
    (hg : 0 ≤ G) (hl : G < √a*F) (hk : H ≤ 1/2) (hk' : H ≤ √a/2)
    (he : (1-η)*m*F^2 ≤ ∑ i ∈ s, e i)
    (hβ : √(∑ i ∈ s, (β i)^2) ≤ max (√a*F) (G*√(1+H)+F*H)) :
    ∃ i ∈ s, (max (β i) 0)^2 ≤ (20*a)*e i/m-a*F^2/m := by
  refine score_average hm hs (by positivity) ha.le he ?_
  have ht : √(1+H) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have hr : √(∑ i ∈ s, (β i)^2) ≤ 3*√a*F := by
    refine hβ.trans (max_le (by linarith) ?_)
    linarith [mul_le_mul_of_nonneg_left ht hg,mul_le_mul_of_nonneg_left hk' hf]
  have hb := pow_le_pow_left₀ (Real.sqrt_nonneg _) hr 2
  rw [Real.sq_sqrt (by positivity),mul_pow,mul_pow,Real.sq_sqrt ha.le] at hb
  refine hb.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  nlinarith

end CausalEraseGatesRaiseLinearAttentionRecall
