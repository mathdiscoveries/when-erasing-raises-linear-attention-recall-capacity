/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Protection

/-!
# A finite upper bound uniform over all admissible schedules
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
open scoped InnerProductSpace RealInnerProductSpace Matrix.Norms.Frobenius
variable {r d m N : ℕ} [NeZero r] [NeZero d] {f : Fin m → Fin N}
variable {n : ℕ} {L A R C U ϑ θ H κ G τ c γ : ℝ}
    {I J : Finset (Fin N)} {S : Sample r d N → Matrix (Fin r) (Fin d) ℝ}
variable {erase : Bool} {e : ℝ}

theorem finite_converse
    (hn : n < N) (hsep : m ≤ n) (hmode : c = if erase then 1 else 0)
    (hL : 1 ≤ L) (ha : (d:ℝ)*A^2 = 40*L)
    (hm : 0 < m) (hm' : (r:ℝ)*d/m ≤ 3*L)
    (hθ : 0 < θ) (hθ' : θ ≤ 1/200) (hC : 80 ≤ θ*C^2) (hH : H ≤ 1/2)
    (hA : 0 < A) (hR : 0 ≤ R) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hA' : A ≤ τ) (hR' : R ≤ 1/2)
    (hG : 1 ≤ G) (hτ : 0 ≤ τ) (hτ' : τ*G ≤ 1/20)
    (hr' : ((N-n:ℕ):ℝ)*R ≤ τ) (ha' : ((N-n:ℕ):ℝ)*A*c ≤ τ)
    (hg' : G = A*(8*√d)) (hC' : 10000 ≤ C^2)
    (hϑ : 0 < ϑ) (hcϑ : 80 ≤ ϑ*C^2)
    (hRr : 40*L ≤ (r:ℝ)*R^2) (hCpos : 0 < C)
    (hloss : 72*τ*G*C*√L ≤ γ) (hbig : 1120*L ≤ (m:ℝ))
    (hmq : (m:ℝ) ≤ Real.exp L) (hwq : ((N-n:ℕ):ℝ) ≤ Real.exp L)
    (B : Set (Sample r d m)) (hB : ∀ z ∉ B,
      ((fun i => (z i).1),fun i => (z i).2) ∉ flatFailure r d m (2/√θ) H κ ∧
      (∀ v : Direction r, projectionEnergy (fun i => (z i).2) Finset.univ v.val ≤ 2*m) ∧
      (∀ v : Direction d, projectionEnergy (fun i => (z i).1) Finset.univ v.val ≤ 2*m))
    (hcross : ∀ (S : Sample r d N → Matrix (Fin r) (Fin d) ℝ),
      (∀ i j, Measurable fun z => S z i j) →
      (∀ z x : Sample r d N, (∀ i : Fin N, i.val < n → z i = x i) → S z = S x) →
      (sampleLaw r d N).real {z | 0 < ‖S z‖ ∧ ¬ ∃ i : Fin N, i.val < m ∧
      |(z i).2.val ⬝ᵥ (S z *ᵥ (z i).1.val)| ≤ 2/√ϑ*‖S z‖/√m ∧
      (r:ℝ)*(∑ b, ((S z)ᵀ *ᵥ (z i).2.val) b ^ 2) ≤ 2*‖S z‖^2/ϑ ∧
      ∃ j : Fin N, n ≤ j.val ∧ 0 ≤ ⟪(z i).1.val,(z j).1.val⟫_ℝ ∧
        (z i).2.val ⬝ᵥ (S z *ᵥ (z i).1.val) + γ*√(L/((r:ℝ)*d))*‖S z‖ ≤
          (z j).2.val ⬝ᵥ (S z *ᵥ (z i).1.val)} ≤ e) :
    supRecall erase r d N ≤ e + ((sampleLaw r d m).real B + 16*Real.exp (-L)) := by
  let _ := spherical_probability r
  let _ := spherical_probability d
  let _ := sampleLaw_probability r d m
  let _ := sampleLaw_probability r d N
  have dr := NeZero.pos r
  have dd := NeZero.pos d
  have hl : 0 < L := by linarith
  let f : Fin m → Fin N := Fin.castLE (by omega)
  have hf : Function.Injective f := fun _ _ h => Fin.ext (congrArg (fun i : Fin N => i.val) h)
  have hfv (i : Fin m) : (f i).val < m := i.isLt
  let a : Fin N := ⟨n,hn⟩
  let J := Finset.Ici a
  let I := Finset.univ.image f ∪ J
  have hj (i : Fin N) : i ∈ J ↔ n ≤ i.val := Finset.mem_Ici
  have ho : ∀ i, f i ∉ J := fun i h => (hfv i).not_ge (hsep.trans ((hj _).mp h))
  have hI (i : Fin N) (hi : i.val < m ∨ n ≤ i.val) : i ∈ I := by
    apply Finset.mem_union.mpr
    rcases hi with hi | hi
    · exact .inl (Finset.mem_image.mpr ⟨⟨i.val,hi⟩,Finset.mem_univ _,rfl⟩)
    exact .inr ((hj i).mpr hi)
  have hJ : (J.card:ℝ) ≤ Real.exp L := by rw [Fin.card_Ici]; exact hwq
  have hi' : (I.card:ℝ) ≤ 2*Real.exp L := by
    have h : I.card ≤ m+J.card := by
      apply (Finset.card_union_le _ _).trans
      exact Nat.add_le_add_right (Finset.card_image_le.trans (by simp)) _
    exact (show (I.card:ℝ) ≤ (m:ℝ)+J.card by exact_mod_cast h).trans (by linarith)
  have rate : (J.card:ℝ)*((4+I.card*6)*Real.exp (-(10*L))) ≤ 16*Real.exp (-L) := by
    have hb : 4+(I.card:ℝ)*6 ≤ 16*Real.exp L := by
      linarith [Real.one_le_exp hl.le]
    calc
      _ ≤ Real.exp L*(16*Real.exp L*Real.exp (-(10*L))) := by gcongr
      _ = 16*Real.exp (L+L+ -(10*L)) := by rw [Real.exp_add,Real.exp_add]; ring
      _ ≤ _ := by gcongr; linarith
  have hprev := (subsample_law ((spherical d).prod (spherical r)) hf).measure_preimage_le B
  have hpre := ENNReal.toReal_mono (measure_ne_top _ _) hprev
  apply csSup_le (strategies_nonempty erase r d N)
  rintro p ⟨g,hg,rfl⟩
  obtain ⟨D,_,hN,hstep,hmD,had⟩ := memory_states hg
  have hfix (j : Fin N) (h : j ∈ J) (z x : Sample r d N)
      (he : ∀ i, i ≠ j → z i = x i) : D n z = D n x := by
    have := (hj j).mp h
    exact had n z x fun i hi => he i (by omega)
  have hlate := late_regular I J hf ho hbig (hmD n) hfix hl.le hA hR ha.ge hRr
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    (add_le_add (hcross _ (hmD n) (had n)) ((measureReal_union_le _ _).trans
      (add_le_add hpre (hlate.trans rate)))))
  intro z hz
  by_cases hbad : z ∘ f ∈ B
  · exact .inr (.inl hbad)
  apply or_iff_not_imp_right.mpr
  intro hgood
  obtain ⟨hflat,hx,hy⟩ := hB _ hbad
  let U := C*√L*√(L/((r:ℝ)*d))*‖D n z‖
  have he : (r:ℝ)*d*U^2 = C^2*L^2*‖D n z‖^2 := by
    unfold U
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hl.le,Real.sq_sqrt (by positivity)]
    field_simp
  have hs : 72*τ*G*U ≤ γ*√(L/((r:ℝ)*d))*‖D n z‖ := by
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hloss
      (Real.sqrt_nonneg (L/((r:ℝ)*d)))) (norm_nonneg (D n z))
    unfold U
    linarith only [hh]
  exact protection (f := f) (J := J) z hg hN hstep rfl hmode hn hsep hfv hI
    (fun i => (hj i).mpr) hL ha hm hm' hθ hθ' hC hH hA.le hR hc hc' hA' hR'
    hG hτ hτ' hr' ha' hg' hC' hϑ hcϑ (by unfold U; positivity) he hs hflat hx hy
    (of_not_not fun h => hgood (.inr h)) hz

end CausalEraseGatesRaiseLinearAttentionRecall
