/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.LateImage

/-!
# Discarding exceptional old scores for a late value
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
open scoped InnerProductSpace RealInnerProductSpace Matrix.Norms.Frobenius
variable {r d m N : ℕ} [NeZero r] [NeZero d] {f : Fin m → Fin N}

omit [NeZero r] in
theorem discard_scores {y : Fin m → Direction d} {s : Finset (Fin m)}
    (hc : ∀ x : Direction d, projectionEnergy y Finset.univ x.val ≤ 2*m)
    (hs : (1-1/100)*(m:ℝ) ≤ s.card) (M : Matrix (Fin r) (Fin d) ℝ) (v : Direction r)
    {U : ℝ} (hu : 0 ≤ U)
    (he : 200*(∑ b, (Mᵀ *ᵥ v.val) b ^ 2) ≤ (d:ℝ)*U^2) :
    ∃ t : Finset (Fin m), (1-1/20)*(m:ℝ) ≤ t.card ∧
      ∀ i ∈ t, i ∈ s ∧ |v.val ⬝ᵥ (M *ᵥ (y i).val)| ≤ U := by
  have hd := NeZero.pos d
  let x := M.toEuclideanLin.adjoint v.val
  let bad := s.filter fun i => U < |⟪x,(y i).val⟫_ℝ|
  have hb : (bad.card:ℝ) ≤ (m:ℝ)/100 := by
    by_cases h0 : bad.Nonempty
    · have hn := energy_interval (L := 0) (fun u => ⟨by unfold projectionEnergy; positivity,hc u⟩) x
      have hh : (bad.card:ℝ)*((d:ℝ)*U^2) < 2*m*‖x‖^2 := by
        calc
          _ = ∑ _i ∈ bad, (d:ℝ)*U^2 := by rw [Finset.sum_const,nsmul_eq_mul]
          _ < projectionEnergy y bad x := by
            apply Finset.sum_lt_sum_of_nonempty h0
            intro i hi
            have hi' := (Finset.mem_filter.mp hi).2
            apply mul_lt_mul_of_pos_left _ (by positivity : 0 < (d:ℝ))
            simpa only [sq_abs] using pow_lt_pow_left₀ hi' hu (by decide : 2 ≠ 0)
          _ ≤ _ := (energy_le_full y bad x).trans hn.2
      rw [adjoint_energy] at he
      change 200*‖x‖^2 ≤ _ at he
      by_contra! h
      nlinarith only [hh,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) m),
        mul_le_mul_of_nonneg_right h.le (show 0 ≤ (d:ℝ)*U^2 by positivity)]
    · rw [Finset.not_nonempty_iff_eq_empty.mp h0,Finset.card_empty,Nat.cast_zero]
      positivity
  refine ⟨s \ bad,?_,?_⟩
  · have hh : ((s \ bad).card:ℝ) + bad.card = s.card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ s)
    linarith [Nat.cast_nonneg (α := ℝ) m]
  · intro i hi
    obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp hi
    refine ⟨hi,?_⟩
    rw [adjoint_score]
    exact le_of_not_gt fun h => hn (Finset.mem_filter.mpr ⟨hi,h⟩)

omit [NeZero r] in
theorem late_pick (z : Sample r d N) (j : Fin N) (w : ℝ)
    {s : Finset (Fin m)} {T : Fin N → Prop}
    (hc : ∀ x : Direction d, projectionEnergy (fun i => (z (f i)).1) Finset.univ x.val ≤ 2*m)
    (hs : (1-1/100)*(m:ℝ) ≤ s.card) (ht : ∀ i ∈ s, T (f i))
    (M : Matrix (Fin r) (Fin d) ℝ) {U A G : ℝ} (hu : 0 ≤ U)
    (ha : 0 ≤ A) (hg : G = A*(8*√d))
    (he : 200*(∑ b, (Mᵀ *ᵥ (z j).2.val) b ^ 2) ≤ (d:ℝ)*U^2)
    (hsign :
      ∀ s : Finset (Fin m), (1-1/20)*(m:ℝ) ≤ s.card →
        (∃ i ∈ s, 1/(8*√d) ≤ ⟪(z j).1.val,(z (f i)).1.val⟫_ℝ) ∧
        (∃ i ∈ s, 1/(8*√d) ≤ -⟪(z j).1.val,(z (f i)).1.val⟫_ℝ)) :
    ∃ i, T i ∧ |(z j).2.val ⬝ᵥ (M *ᵥ (z i).1.val)| ≤ U ∧
      A*|w| ≤ G*(⟪(z j).1.val,(z i).1.val⟫_ℝ*w) := by
  have hd := NeZero.pos d
  obtain ⟨t,ht',hok⟩ := discard_scores hc hs M (z j).2 hu he
  obtain ⟨⟨i,hi,h₁⟩,⟨l,hl,h₂⟩⟩ := hsign t ht'
  rw [hg]
  rw [div_le_iff₀ (by positivity)] at h₁ h₂
  rcases le_total 0 w with hw | hw
  · refine ⟨f i,ht i (hok i hi).1,(hok i hi).2,?_⟩
    rw [abs_of_nonneg hw,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [mul_le_mul_of_nonneg_right h₁ hw]) ha
  · refine ⟨f l,ht l (hok l hl).1,(hok l hl).2,?_⟩
    rw [abs_of_nonpos hw,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [mul_le_mul_of_nonpos_right h₂ hw]) ha

end CausalEraseGatesRaiseLinearAttentionRecall
