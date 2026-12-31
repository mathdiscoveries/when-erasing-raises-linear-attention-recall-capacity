/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.EpochImages

/-!
# Fresh values against old readouts after removing the self term
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d m : ℕ} [NeZero r] [NeZero d]
    (J : Finset (Fin m)) (S : Sample r d m → Matrix (Fin r) (Fin d) ℝ)
    (hm : Measurable S)
    (hf : ∀ x y, (∀ i, i ∉ J → x i = y i) → S x = S y)
    {a b C : ℝ}
local notation "K" => (fun (x : Sample r d m) j => Subtype.val (Prod.fst (x j)))
local notation "V" => (fun (x : Sample r d m) j => Subtype.val (Prod.snd (x j)))
local notation "W" => (fun (x : Sample r d m) i => Matrix.toEuclideanLin (S x) (K x i))
local notation "U" => (fun (x : Sample r d m) i => Matrix.toEuclideanLin (Matrix.transpose (S x)) (V x i))
local notation "F" => (fun (x : Sample r d m) => Matrix.trace (Matrix.transpose (S x)*S x))

variable (w : Sample r d m → Fin m → ℝ)
    (hw : ∀ i, Measurable fun x => w x i)
    (hwf : ∀ x y, (∀ i, i ∉ J → x i = y i) → w x = w y)
local notation "R" => (fun (x : Sample r d m) i => W x i - (w x i) • (V x i))

/-- Two tails for an old residual tested by a fresh value. -/
theorem residual_test (j : Fin m) (Y : Sample r d m → EuclideanSpace ℝ (Fin r))
    (hY : Measurable Y) (hfix : ∀ x y, (∀ i, i ≠ j → x i = y i) → Y x = Y y)
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 2*C*b ≤ (r:ℝ)*a^2) :
    (sampleLaw r d m).real {x | ¬ (‖Y x‖^2 ≤ C → |⟪V x j,Y x⟫_ℝ| ≤ a)} ≤ 2*exp (-b) := by
  let _ := spherical_probability r
  let _ := spherical_probability d
  let _ := sampleLaw_probability r d m
  have h₁ := group_cap ((spherical d).prod (spherical r)) {j}
    (v := Prod.snd) measurePreserving_snd Y hY
    (fun x y h => hfix x y fun i hi => h i (by simpa using hi)) ha hb hc
  have h₂ := group_cap ((spherical d).prod (spherical r)) {j}
    (v := Prod.snd) measurePreserving_snd (fun x => -Y x) hY.neg
    (fun x y h => congrArg Neg.neg (hfix x y fun i hi => h i (by simpa using hi))) ha hb hc
  simp only [Finset.card_singleton,pow_one,norm_neg,inner_neg_left] at h₁ h₂
  rw [two_mul]
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add h₁ h₂))
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx
  rw [not_imp,not_le,real_inner_comm] at hx
  rcases lt_abs.mp hx.2 with h | h
  · exact Or.inl ⟨hx.1,fun i hi => by rw [Finset.mem_singleton.mp hi]; exact h.le⟩
  exact Or.inr ⟨hx.1,fun i hi => by rw [Finset.mem_singleton.mp hi]; exact h.le⟩

include hm hf hw hwf in
theorem epoch_value {i j} (hi : i ∉ J) (hj : j ∈ J)
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 2*C*b ≤ (r:ℝ)*a^2) :
    (sampleLaw r d m).real {x | ¬ (‖R x i‖^2 ≤ C →
      |⟪V x j,W x i⟫_ℝ| ≤ a + |w x i| * |⟪V x j,V x i⟫_ℝ|)} ≤ 2*exp (-b) := by
  let _ := sampleLaw_probability r d m
  have hY : Measurable fun x => R x i :=
    (repair_eval_measurable hm (by fun_prop)).sub ((hw i).smul (by fun_prop))
  have hfix (x y : Sample r d m) (h : ∀ l, l ≠ j → x l = y l) : R x i = R y i := by
    have he (l) (hl : l ∉ J) := h l (fun e => hl (e.symm ▸ hj))
    simp only [hf x y he,hwf x y he,he i hi]
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (residual_test j (fun x => R x i) hY hfix ha hb hc)
  intro x hx hh
  apply hx
  intro h
  have h' := hh h
  rw [inner_sub_right,real_inner_smul_right] at h'
  rw [← abs_mul]
  have ht (u v : ℝ) (h : |u-v| ≤ a) : |u| ≤ a + |v| := by
    simpa only [sub_zero] using (abs_sub_le u v 0).trans (add_le_add h le_rfl)
  exact ht _ _ h'
end CausalEraseGatesRaiseLinearAttentionRecall
