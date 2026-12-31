/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.WriteControl

/-!
# Deterministic persistence of crossings on a terminal window
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real



variable {N n : ℕ} {V K : Fin N → Fin N → ℝ} {b w : Fin N → ℝ}
    {Y : ℕ → Fin N → Fin N → ℝ} {A R c W X U : ℝ}

variable {τ G : ℝ}

/-- The comparison at an old key survives up to an explicit loss. The selection
hypothesis supplies an old witness for each signed late write. -/
theorem persistence
    (step : ∀ t v i : Fin N, Y (t.val+1) v i =
      Y t.val v i + K t i * (w t*V v t - b t*Y t.val v t))
    (hA : 0 ≤ A) (hR : 0 ≤ R) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hb : ∀ t : Fin N, n ≤ t.val → b t ∈ Set.Icc 0 c)
    (hU : 0 ≤ U) (hn : n < N) (hA' : A ≤ τ) (hR' : R ≤ 1/2)
    (hG : 1 ≤ G) (hτ : 0 ≤ τ) (hτ' : τ*G ≤ 1/20)
    (hr' : ((N-n:ℕ):ℝ)*R ≤ τ) (ha' : ((N-n:ℕ):ℝ)*A*c ≤ τ)
    (T : Fin N → Prop) (ht : ∀ i, T i → i.val < n)
    (hK : ∀ t i : Fin N, n ≤ t.val → (T i ∨ n ≤ i.val) → t ≠ i → |K t i| ≤ A)
    (hV : ∀ t i : Fin N, n ≤ t.val → (T i ∨ n ≤ i.val) → t ≠ i → |V i t| ≤ R)
    (hv : ∀ i, V i i = 1) (hk : ∀ i, K i i = 1)
    (hY : ∀ t v : Fin N, n ≤ t.val → (T v ∨ n ≤ v.val) → |Y n v t| ≤ U)
    (hdiag : ∀ i, T i → |Y n i i| ≤ U)
    (hpick : ∀ j : Fin N, n ≤ j.val → ∃ i, T i ∧ |Y n j i| ≤ U ∧ A*|w j| ≤ G*(K j i*w j))
    (hrec : ∀ i j : Fin N, i ≠ j → Y N j i < Y N i i) :
    0 < U ∧ ∀ i j : Fin N, T i → n ≤ j.val → 0 ≤ K j i →
      Y n j i - Y n i i - 72*τ*G*U ≤ Y N j i - Y N i i := by
  have hG' : 0 < G := by linarith
  have hsmall : τ ≤ 1/4 := by linarith [le_mul_of_one_le_right hτ hG]
  let J := Finset.univ.filter fun i : Fin N => n ≤ i.val
  have hj (i : Fin N) : i ∈ J ↔ n ≤ i.val := by simp [J]
  have hne : J.Nonempty := ⟨⟨n,hn⟩,(hj _).mpr le_rfl⟩
  obtain ⟨s,hs,hmax⟩ := Finset.exists_max_image J (fun i => |w i|) hne
  have hsn := (hj s).mp hs
  let W := |w s|
  have hW : 0 ≤ W := abs_nonneg _
  have hw : ∀ j : Fin N, n ≤ j.val → |w j| ≤ W := fun j h => hmax j ((hj j).mpr h)
  let E := ((N-n:ℕ):ℝ)*(A*(W*R+c*(2*(U+A*W))))
  have htay (v : Fin N) (h : T v ∨ n ≤ v.val) :=
    readout_tail step hA hR hc hW hb hw hU (hr'.trans hsmall) (ha'.trans hsmall)
      (fun t i h₁ h₂ => hK t i h₁ (.inr h₂)) v (hv v)
      (fun t h₁ => hV t v h₁ h) (fun i h₁ => hY i v h₁ h) hn.le
  have hdi (i : Fin N) (hi : T i) : |Y N i i - Y n i i| ≤ E := by
    have hi' := ht i hi
    have h := (htay i (.inl hi)).1 i (fun t ht' => hK t i ht' (.inl hi) (by omega))
    rwa [ite_eq_right (by omega), sub_zero] at h
  have hriv (i j : Fin N) (hi : T i) (hj' : n ≤ j.val) :
      |Y N j i - Y n j i - K j i*w j| ≤ E := by
    have hi' := ht i hi
    have h := (htay j (.inr hj')).1 i (fun t ht' => hK t i ht' (.inl hi) (by omega))
    rwa [ite_eq_left hj'] at h
  have hm : A*W < G*(2*U+2*E) := by
    obtain ⟨i,hi,h₁,h₂⟩ := hpick s hsn
    have hi' := ht i hi
    refine h₂.trans_lt (mul_lt_mul_of_pos_left ?_ hG')
    linarith [(abs_le.mp h₁).1,(abs_le.mp (hdiag i hi)).2,(abs_le.mp (hdi i hi)).2,
      (abs_le.mp (hriv i s hi hsn)).1,hrec i s (by omega)]
  obtain ⟨hu,_,he,hd⟩ := write_control hA hW hU hG hτ hτ' hr' ha' rfl hm
  refine ⟨hu,?_⟩
  intro i j hi hj' hki
  have hi' := ht i hi
  have hy := (htay j (.inr hj')).2 j hj' le_rfl (hk j) hc'
  rw [hv, mul_one] at hy
  have hz := (htay i (.inl hi)).2 j hj' (by omega) (hk j) hc'
  have hl := negative_write (by positivity : 0 ≤ 11*G*U)
    ((hV j i hj' (.inl hi) (by omega)).trans hR') (hy.trans hd) (hz.trans hd) (hrec j i (by omega))
  exact persistence_loss hG hU ⟨hki, (le_abs_self _).trans
    ((hK j i hj' (.inl hi) (by omega)).trans hA')⟩ hl he (hdi i hi) (hriv i j hi hj')

end CausalEraseGatesRaiseLinearAttentionRecall
