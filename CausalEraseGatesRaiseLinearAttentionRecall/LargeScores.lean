/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Diagonal
public import CausalEraseGatesRaiseLinearAttentionRecall.Duality

/-!
# Counting large absolute diagonal scores by one signed test
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
variable {m : ℕ}

theorem diagonal_count (hm : 0 < m)
    {T A ϑ F B : ℝ} (hϑ : 0 < ϑ) (hT : 0 < T) (hA : T ≤ A)
    (hF : 0 ≤ F) (ht : 2 ≤ T*√ϑ) (hb : B ≤ 2*F)
    {β : Fin m → ℝ} (h : ∀ a : FlatCoefficients m A, ∑ i, a.val i * β i ≤ B)
    (s : Finset (Fin m)) (hs : ∀ i ∈ s, T*F/√m < |β i|) :
    (s.card:ℝ) < ϑ*m := by
  by_contra! hn
  have hsc : 0 < (s.card:ℝ) := lt_of_lt_of_le (by positivity) hn
  have hs' : s.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hsc)
  let L := √(s.card:ℝ)
  have hL : 0 < L := by unfold L; positivity
  have he : L^2 = s.card := Real.sq_sqrt hsc.le
  have h2 : 2 ≤ T/√m*L := calc
    _ ≤ T*√ϑ := ht
    _ = T/√m*√(ϑ*m) := by rw [Real.sqrt_mul hϑ.le]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hn) (by positivity)
  let u (i : Fin m) : ℝ := if β i < 0 then -1 else 1
  have hu (i) : |u i| = 1 := by unfold u; split <;> norm_num
  have hv (i) : u i * β i = |β i| := by
    unfold u
    split
    · rename_i hi; rw [abs_of_neg hi,neg_one_mul]
    · rename_i hi; rw [abs_of_nonneg (le_of_not_gt hi),one_mul]
  have hsum : ∑ i ∈ s, (u i)^2 ≤ L^2 := by
    simp_rw [← sq_abs (u _),hu,he]
    simp
  have htest := flat_subset (hT.le.trans hA) h s u hL hsum fun i _ => by
    rw [hu]
    exact (show (1:ℝ) ≤ 2 by norm_num).trans (h2.trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hA (by positivity)) hL.le))
  have hstrict : ∑ _i ∈ s, T*F/√m < ∑ i ∈ s, u i * β i :=
    Finset.sum_lt_sum_of_nonempty hs' fun i hi => by rw [hv]; exact hs i hi
  rw [Finset.sum_const,nsmul_eq_mul,← he] at hstrict
  have hlow : B*L ≤ L^2 * (T*F/√m) := calc
    _ ≤ 2*F*L := mul_le_mul_of_nonneg_right hb hL.le
    _ ≤ T/√m*L*F*L := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h2 hF) hL.le
    _ = _ := by ring
  exact hstrict.not_ge (htest.trans hlow)

variable {r d l : ℕ} {T η κ : ℝ} {y : Fin m → Direction d} {x : Fin m → Direction r}

theorem large_scores (hm : 0 < m) {ϑ : ℝ} (hϑ : 0 < ϑ)
    (ht : 2/√ϑ ≤ T) (hη : η ≤ 1/2) (h : (y,x) ∉ flatFailure r d m T η κ)
    (S : Matrix (Fin r) (Fin d) ℝ) :
    ((Finset.univ.filter fun i => 2/√ϑ*‖S‖/√m <
      |(x i).val ⬝ᵥ (S *ᵥ (y i).val)|).card:ℝ) < ϑ*m := by
  refine diagonal_count hm hϑ (by positivity) ht (norm_nonneg _)
    (by rw [div_mul_cancel₀ _ (by positivity)]) ?_ (flat_dual h S) _
    (fun _ hi => (Finset.mem_filter.mp hi).2)
  rw [mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩)
    (norm_nonneg _)

end CausalEraseGatesRaiseLinearAttentionRecall
