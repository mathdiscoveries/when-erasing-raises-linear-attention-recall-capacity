/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.OldItems

/-!
# A uniform choice of old scores for the two residual regimes
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix
open scoped InnerProductSpace RealInnerProductSpace Matrix.Norms.Frobenius
variable {m r d q : ℕ} {ϑ a η H κ : ℝ}
  {y : Fin m → Direction d} {x : Fin m → Direction r}


theorem old_selection (hm : 0 < m) (hq : 0 < q) (hr : q ≤ r)
    (hl : (q:ℝ) ≤ κ*(min r d:ℕ))
    (hϑ : 0 < ϑ) (hu : ϑ ≤ 1/200) (ha : 0 < a) (ha' : a ≤ 1)
    (hη : 0 < η) (hη' : η ≤ 1/12)
    (hH : 0 ≤ H) (hH' : H ≤ η*√a/8)
    (h : (y,x) ∉ flatFailure r d m (2/√ϑ/√a) H κ)
    (hx : ∀ v : Direction r, projectionEnergy x Finset.univ v.val ≤ 2*m)
    (hy : ∀ v : Direction d, projectionEnergy y Finset.univ v.val ≤ 2*m)
    (hy' : ∀ s : Finset (Fin m), (1-4*ϑ)*m ≤ (s.card:ℝ) →
      ∀ v : Direction d, (1-η)*m ≤ projectionEnergy y s v.val)
    (S : Matrix (Fin r) (Fin d) ℝ) (hf : 0 < ‖S‖) :
    ∃ R : Matrix (Fin r) (Fin d) ℝ,
      (∀ v, ‖R.toEuclideanLin.adjoint v‖^2 ≤ ‖S‖^2/q * ‖v‖^2) ∧
      (∀ k k', ⟪S.toEuclideanLin k - R.toEuclideanLin k,R.toEuclideanLin k'⟫_ℝ = 0) ∧
      ∃ s : Finset (Fin m), (1-2*ϑ)*m ≤ (s.card:ℝ) ∧
        (∀ i ∈ s, |(x i).val ⬝ᵥ (S *ᵥ (y i).val)| ≤ 2/√ϑ*‖S‖/√m ∧
          (r:ℝ)*(∑ b, (Sᵀ *ᵥ (x i).val) b ^ 2) ≤ 2*‖S‖^2/ϑ) ∧
        ∀ t ⊆ s, (1-4*ϑ)*m ≤ (t.card:ℝ) →
        (√a*‖S‖ ≤ ‖R‖ → ∃ i ∈ t, (max ((x i).val ⬝ᵥ (S *ᵥ (y i).val)) 0)^2 ≤
          (1+3*η)*((d:ℝ)*∑ b, (R *ᵥ (y i).val) b ^ 2)/m-η*‖R‖^2/m) ∧
        (‖R‖ < √a*‖S‖ → ∃ i ∈ t, (max ((x i).val ⬝ᵥ (S *ᵥ (y i).val)) 0)^2 ≤
          (20*a)*((d:ℝ)*∑ b, (S *ᵥ (y i).val) b ^ 2)/m-a*‖S‖^2/m) := by
  have ha1 : √a ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num,by simpa using ha'⟩
  have ht : 2/√ϑ ≤ 2/√ϑ/√a := (le_div_iff₀ (by positivity)).mpr
    (mul_le_of_le_one_right (by positivity) ha1)
  have hk : H ≤ η/8 := hH'.trans
    (div_le_div_of_nonneg_right (mul_le_of_le_one_right hη.le ha1) (by norm_num))
  have hk' : H ≤ 1/2 := by linarith
  obtain ⟨s,hs,hs'⟩ := old_items hm hϑ ht hk' h hx S hf
  obtain ⟨R,X,W,hX,hW,hb,ho,hβ⟩ := spectral_split S hq hr
  refine ⟨R,hb,ho,s,hs,hs',?_⟩
  intro t hts ht'
  have hn : t.Nonempty := Finset.card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp
    (lt_of_lt_of_le (mul_pos (by linarith) (by positivity)) ht'))
  have hc : ∀ v : Direction d, projectionEnergy y t v.val ∈ Set.Icc ((1-η)*m) (2*m) :=
    fun v => ⟨hy' t ht' v,(energy_le_full _ _ _).trans (hy v)⟩
  have hz := restricted_scores (by positivity) ha hf hH h hl R hX hW
    (β := fun i => (x i).val ⬝ᵥ (S *ᵥ (y i).val))
    (fun i => hβ _ _) t (fun i hi => (hs' i (hts hi)).1)
  exact ⟨fun hg => score_many hm hn hη hη' hf.le (norm_nonneg _) hg hk hH'
      (matrix_energy hc R).1 hz,
    fun hg => score_few hm hn ha hη' hf.le (norm_nonneg _) hg hk'
      (by nlinarith [Real.sqrt_nonneg a]) (matrix_energy hc S).1 hz⟩

end CausalEraseGatesRaiseLinearAttentionRecall
