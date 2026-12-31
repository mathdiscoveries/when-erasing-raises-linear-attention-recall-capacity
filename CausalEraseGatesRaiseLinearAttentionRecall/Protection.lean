/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Retained

/-!
# Excluding successful recall on a regular window with a crossing
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
open scoped InnerProductSpace RealInnerProductSpace Matrix.Norms.Frobenius
variable {r d m N : ℕ} [NeZero r] [NeZero d] {f : Fin m → Fin N}
variable {n : ℕ} {L A R C U ϑ θ H κ G τ c γ : ℝ}
    {I J : Finset (Fin N)} {S : Sample r d N → Matrix (Fin r) (Fin d) ℝ}

theorem protection (z : Sample r d N)
    {erase : Bool} {g : Schedule r d N} (hadm : Admissible erase g)
    {D : ℕ → Sample r d N → Matrix (Fin r) (Fin d) ℝ}
    (hN : ∀ z, D N z = memory g z)
    (hstep : ∀ t : Fin N, ∀ z : Sample r d N,
        let k : Fin d → ℝ := (z t).1.val
        let v : Fin r → ℝ := (z t).2.val
        let a := g t (fun i => z i.val)
        D (t.val+1) z = D t.val z * (1 - a.1 • vecMulVec k k) + a.2 • vecMulVec v k)
    (hS : S = D n) (hmode : c = if erase then 1 else 0)
    (hn : n < N) (hsep : m ≤ n) (hf : ∀ i, (f i).val < m)
    (hI : ∀ i : Fin N, i.val < m ∨ n ≤ i.val → i ∈ I)
    (hJ : ∀ i : Fin N, n ≤ i.val → i ∈ J)
    (hL : 1 ≤ L) (ha : (d:ℝ)*A^2 = 40*L)
    (hm : 0 < m) (hm' : (r:ℝ)*d/m ≤ 3*L)
    (hθ : 0 < θ) (hθ' : θ ≤ 1/200) (hC : 80 ≤ θ*C^2) (hH : H ≤ 1/2)
    (hA : 0 ≤ A) (hR : 0 ≤ R) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hA' : A ≤ τ) (hR' : R ≤ 1/2)
    (hG : 1 ≤ G) (hτ : 0 ≤ τ) (hτ' : τ*G ≤ 1/20)
    (hr' : ((N-n:ℕ):ℝ)*R ≤ τ) (ha' : ((N-n:ℕ):ℝ)*A*c ≤ τ)
    (hg : G = A*(8*√d)) (hC' : 10000 ≤ C^2)
    (hϑ : 0 < ϑ) (hcϑ : 80 ≤ ϑ*C^2)
    (hu : 0 ≤ U) (he : (r:ℝ)*d*U^2 = C^2*L^2*‖S z‖^2)
    (hloss : 72*τ*G*U ≤ γ*√(L/((r:ℝ)*d))*‖S z‖)
    (hflat : ((fun i => (z (f i)).1),fun i => (z (f i)).2) ∉ flatFailure r d m (2/√θ) H κ)
    (hx : ∀ v : Direction r, projectionEnergy (fun i => (z (f i)).2) Finset.univ v.val ≤ 2*m)
    (hy : ∀ v : Direction d, projectionEnergy (fun i => (z (f i)).1) Finset.univ v.val ≤ 2*m)
    (hlate : ∀ j ∈ J,
      ((r:ℝ)*(∑ b, ((S z)ᵀ *ᵥ (z j).2.val) b ^ 2) ≤ 50*L*‖S z‖^2) ∧
      (
      ∀ s : Finset (Fin m), (1-1/20)*(m:ℝ) ≤ s.card →
        (∃ i ∈ s, 1/(8*√d) ≤ ⟪(z j).1.val,(z (f i)).1.val⟫_ℝ) ∧
        (∃ i ∈ s, 1/(8*√d) ≤ -⟪(z j).1.val,(z (f i)).1.val⟫_ℝ)) ∧
      ∀ i ∈ I,
        (i ≠ j → |⟪(z j).1.val,(z i).1.val⟫_ℝ| ≤ A ∧ |⟪(z i).2.val,(z j).2.val⟫_ℝ| ≤ R) ∧
        |(z i).2.val ⬝ᵥ (S z *ᵥ (z j).1.val)| ≤ A*√(∑ b, ((S z)ᵀ *ᵥ (z i).2.val) b ^ 2))
    (hrec : Perfect g z) :
    0 < ‖S z‖ ∧ ¬ ∃ i : Fin N, i.val < m ∧
      |(z i).2.val ⬝ᵥ (S z *ᵥ (z i).1.val)| ≤ 2/√ϑ*‖S z‖/√m ∧
      (r:ℝ)*(∑ b, ((S z)ᵀ *ᵥ (z i).2.val) b ^ 2) ≤ 2*‖S z‖^2/ϑ ∧
      ∃ j : Fin N, n ≤ j.val ∧ 0 ≤ ⟪(z i).1.val,(z j).1.val⟫_ℝ ∧
        (z i).2.val ⬝ᵥ (S z *ᵥ (z i).1.val) + γ*√(L/((r:ℝ)*d))*‖S z‖ ≤
          (z j).2.val ⬝ᵥ (S z *ᵥ (z i).1.val) := by
  let K (i j : Fin N) := ⟪(z i).1.val,(z j).1.val⟫_ℝ
  let V (i j : Fin N) := ⟪(z i).2.val,(z j).2.val⟫_ℝ
  let Y (t : ℕ) (v i : Fin N) := (z v).2.val ⬝ᵥ (D t z *ᵥ (z i).1.val)
  let b (i : Fin N) := (g i (fun t => z t.val)).1
  let w (i : Fin N) := (g i (fun t => z t.val)).2
  have step : ∀ t v i : Fin N, Y (t.val+1) v i =
      Y t.val v i + K t i * (w t*V v t - b t*Y t.val v t) := by
    intro t v i
    unfold Y K V
    rw [hstep,inner_dot,inner_dot]
    exact score_step _ _ _ _ _ _ _
  have hb : ∀ i : Fin N, n ≤ i.val → b i ∈ Set.Icc 0 c := by
    intro i _
    have h := (hadm i).2 (fun t => z t.val)
    rw [hmode]
    split
    · exact h.1
    · rename_i hfalse
      unfold b
      rw [h.2 (Bool.not_eq_true _ |>.mp hfalse)]
      exact ⟨le_rfl,le_rfl⟩
  let T (i : Fin N) := i.val < m ∧ |(z i).2.val ⬝ᵥ (S z *ᵥ (z i).1.val)| ≤ U ∧
    A*√(∑ b, ((S z)ᵀ *ᵥ (z i).2.val) b ^ 2) ≤ U
  have ht (i) (hi : T i) : i.val < n := hi.1.trans_le hsep
  have mem (i : Fin N) (h : T i ∨ n ≤ i.val) := hI i (h.imp_left fun hi => hi.1)
  have dr := NeZero.pos r
  have dd := NeZero.pos d
  have hsc (j : Fin N) (hj : n ≤ j.val) :=
    late_scales (by positivity) (by positivity) hL (norm_nonneg _) ha hu he hC'
      (hlate j (hJ j hj)).1 (by positivity)
  obtain ⟨s,hs,hgood⟩ := retained z hL ha hm hm' hθ hθ' hC hH hu he hflat hx
  have hpick (j : Fin N) (hj : n ≤ j.val) :
      ∃ i, T i ∧ |Y n j i| ≤ U ∧ A*|w j| ≤ G*(K j i*w j) := by
    unfold Y
    rw [← hS]
    exact late_pick z j (w j) hy hs (fun i hi => ⟨hf i,hgood i hi⟩) (S z)
      hu hA hg (hsc j hj).1 (hlate j (hJ j hj)).2.1
  have hr : ∀ i j : Fin N, i ≠ j → Y N j i < Y N i i := by
    intro i j hij
    unfold Y
    rw [hN]
    exact hrec i j hij
  have hY : ∀ t v : Fin N, n ≤ t.val → (T v ∨ n ≤ v.val) → |Y n v t| ≤ U := by
    intro t v ht' hv
    unfold Y
    rw [← hS]
    exact ((hlate t (hJ t ht')).2.2 v (mem v hv)).2.trans
      (hv.elim (fun h => h.2.2) fun h => (hsc v h).2)
  have hdiag (i) (hi : T i) : |Y n i i| ≤ U := by unfold Y; rw [← hS]; exact hi.2.1
  obtain ⟨hpos,hpersist⟩ := persistence step hA hR hc hc' hb hu hn hA' hR' hG hτ hτ'
    hr' ha' T ht
    (fun t i h₁ h₂ h₃ => (((hlate t (hJ t h₁)).2.2 i (mem i h₂)).1 h₃.symm).1)
    (fun t i h₁ h₂ h₃ => (((hlate t (hJ t h₁)).2.2 i (mem i h₂)).1 h₃.symm).2)
    (fun i => (inner_dot _ _).trans (unit_dot _)) (fun i => (inner_dot _ _).trans (unit_dot _))
    hY hdiag hpick hr
  refine ⟨?_,?_⟩
  · by_contra! hz
    rw [le_antisymm hz (norm_nonneg _)] at he
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero] at he
    exact (by positivity : 0 < (r:ℝ)*d*U^2).ne he.symm
  rintro ⟨i,hi,hi',hv,j,hj,hk,hgap⟩
  obtain ⟨h₁,h₂⟩ := old_scales (by positivity) (by positivity) hL (norm_nonneg _) ha hu he
    hϑ hcϑ (by positivity) hm' hv (by positivity)
  have hji : 0 ≤ K j i := by unfold K; rw [real_inner_comm]; exact hk
  have h := hpersist i j ⟨hi,hi'.trans h₁,h₂⟩ hj hji
  unfold Y at h
  rw [← hS] at h
  have h' := hr i j (by omega)
  unfold Y at h'
  linarith only [h,h',hloss,hgap]

end CausalEraseGatesRaiseLinearAttentionRecall
