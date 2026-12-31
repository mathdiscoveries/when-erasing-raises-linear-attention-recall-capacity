/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.CapScales

/-!
# Logarithmic slack for the two crossing regimes
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


/-- Here D and M are logarithms of the window and old-sample sizes.
The three inequalities reserve slack for all fixed prefactors. -/
theorem crossing_exponents
    {L B X D M δ k η σ : ℝ}
    (hL : 0 ≤ L) (hB : k*L ≤ B)
    (hX : 0 ≤ X) (hX' : X ≤ 3*L)
    (hcut : (1+δ/3)*X ≤ 2*L+B)
    (hD : (1/2-δ/16)*B-σ*L ≤ D) (hM : L-σ*L ≤ M)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hk : 0 < k) (hk' : k ≤ 1)
    (hη : 0 < η) (hη' : η ≤ δ/100) (hσ : σ = k*δ/100) :
    2*σ*L-D ≤ -((1+σ)*(45*(k/1000))*X/2) ∧
    2*σ*L-D ≤ M-(1+σ)*(1+6*η)*X/2 ∧
    2*σ*L-D ≤ (1+6*η)*X/(1+k/20)-(1+σ)*(1+6*η)*X := by
  have hs : 0 < σ := hσ.symm ▸ (by positivity : 0 < k*δ/100)
  have hs' : σ ≤ k/100 := by rw [hσ]; gcongr; nlinarith
  have hs'' : σ ≤ δ/100 := by rw [hσ]; nlinarith
  have hs1 : σ ≤ 1/100 := by linarith
  have hb : 0 ≤ B := (by positivity : 0 ≤ k*L).trans hB
  have hd : 7/16*(k*L)-σ*L ≤ D := by nlinarith
  have hsl := mul_le_mul_of_nonneg_right hs' hL
  refine ⟨?_,?_,?_⟩
  · have ht : (1+σ)*(45*(k/1000))*X/2 ≤ 1/10*(k*L) := by
      calc
        _ ≤ (1+1/100)*(45*(k/1000))*(3*L)/2 := by gcongr
        _ ≤ _ := by linarith [show 0 ≤ k*L by positivity]
    linarith [show 0 ≤ k*L by positivity]
  · have ht : (1+σ)*(1+6*η) ≤ (1-δ/8)*(1+δ/3) := by
      nlinarith [mul_le_mul hs'' hη' hη.le (by positivity)]
    have hb' := mul_le_mul_of_nonneg_right ht hX
    have hc := mul_le_mul_of_nonneg_left hcut (show 0 ≤ 1-δ/8 by linarith)
    linarith [mul_le_mul_of_nonneg_right hs'' hL,show 0 ≤ δ*L by positivity]
  have ht : (1+6*η)*X ≤ 4*L := by
    nlinarith [mul_le_mul hη' hX' hX (by positivity),mul_le_mul_of_nonneg_right hδ' hL]
  have hw : (1-k/20)*((1+6*η)*X) ≤ (1+6*η)*X/(1+k/20) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith [show 0 ≤ k^2*(1+6*η)*X by positivity]
  linarith [mul_le_mul_of_nonneg_left ht hk.le,mul_le_mul_of_nonneg_left ht hs.le,
    show 0 ≤ k*L by positivity]

end CausalEraseGatesRaiseLinearAttentionRecall
