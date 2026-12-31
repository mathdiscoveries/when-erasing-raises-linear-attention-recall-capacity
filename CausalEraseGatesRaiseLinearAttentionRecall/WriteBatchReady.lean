/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.BatchProjected
public import CausalEraseGatesRaiseLinearAttentionRecall.RepairExtend
public import CausalEraseGatesRaiseLinearAttentionRecall.WriteSpecialized
public import CausalEraseGatesRaiseLinearAttentionRecall.WriteOmissions
public import CausalEraseGatesRaiseLinearAttentionRecall.WriteChange

/-!
# A simultaneous write transition and projected-value event
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d m : ℕ}
local notation "K" => (fun (x : Sample r d m) i => Subtype.val (Prod.fst (x i)))
local notation "V" => (fun (x : Sample r d m) i => Subtype.val (Prod.snd (x i)))
local notation "A" => (fun (M : Matrix (Fin r) (Fin d) ℝ) (x : Sample r d m) i =>
  Matrix.toEuclideanLin M (K x i))
local notation "B" => (fun (M : Matrix (Fin r) (Fin d) ℝ) (x : Sample r d m) i =>
  Matrix.toEuclideanLin (Matrix.transpose M) (V x i))
local notation "F" => (fun (M : Matrix (Fin r) (Fin d) ℝ) => Matrix.trace (Matrix.transpose M*M))
local notation "Y" => (fun (M : Matrix (Fin r) (Fin d) ℝ) (x : Sample r d m) i j =>
  inner ℝ (V x j) (A M x i))


open MeasureTheory
variable [NeZero r] [NeZero d] {s L u δ : ℝ} {J : Finset (Fin m)}
local notation "X" => Sample r d m
local notation "Mat" => Matrix (Fin r) (Fin d) ℝ

variable (S G : Sample r d m → Matrix (Fin r) (Fin d) ℝ) (hS : Measurable S) (hG : Measurable G)
    (hfix : ∀ x y, (∀ i ∉ J, x i = y i) → S x = S y ∧ G x = G y)
    {c R Γ : ℝ}
include hS hG hfix in
set_option maxHeartbeats 1800000 in
theorem write_batch_ready
    (hu : 1 ≤ u) (hd : 10000000*u ≤ log d) (hr : 10000000*u ≤ log r)
    (he : L = log r+log d) (hm : 0 < m) (hm' : log m ≤ L)
    (hs : 10000*L ≤ s) (hs' : log s ≤ u)
    (ht : 0 < J.card) (ht' : log J.card ≤ L) (ht₀ : 5000000*u ≤ log J.card)
    (hΓ : ∀ x, √(F (G x)) ≤ Γ) (hΓ₁ : 0 < Γ) (hΓ₂ : log Γ ≤ L/2-250000*u)
    (hc : c = 4 + s*(√((r:ℝ)*d)*Γ/J.card))
    (hR : 0 < R) (hR' : log R ≤ log d/2-30000*u)
    (hT : log J.card + 2*log R ≤ L-60000*u)
    (hR₁ : 4 + 2*s*(√((r:ℝ)*d)*Γ/J.card) ≤ R) :
    let q := (r:ℝ)*d/J.card
    let wt := fun (x : X) (i : Fin m) => c - q*((V x i).ofLp ⬝ᵥ (G x *ᵥ (K x i).ofLp))
    let N := fun x => S x + ∑ i ∈ J, wt x i • vecMulVec (V x i).ofLp (K x i).ofLp
    let v₀ := fun x i => if i ∈ J then wt x i else 0
    (sampleLaw r d m).real {x | ¬ (
      ProjectedTests (N x) x J u s L ∧
      ∀ (n : ℕ) (δ : ℝ) (I P : Finset (Fin m)) (w : Fin m → ℝ) (ρ : Fin m → Fin m → ℝ),
      Disjoint P J → (∀ i j, i ≠ j → |⟪K x i,K x j⟫_ℝ| ≤ √(s/d)) →
      StageBounds x I P (S x) w L u δ n →
      (∀ i j, |ρ i j| ≤ 2) → (∀ i j, i ∈ J ∨ j ∈ J → ρ i j = 0) →
      ‖G x‖ ≤ exp (max (log d) (log r)/2-100000*u) →
      (∀ i, ‖B (G x) x i‖ ≤ exp (log d/2-100000*u)) →
      ((∀ j ∈ P, ‖B (G x) x j‖ ≤ exp (log d/2-100000*u)) ∧
       (∀ i ∈ P, ‖A (G x) x i‖ ≤ exp (log r/2-100000*u)) ∧
       ∀ i ∈ P, ∀ j ∈ P, |Y (G x) x i j-ρ i j| ≤ exp (-100000*u)) →
      BatchChange x P J (S x) (N x) w (v₀ x) ρ L u)} ≤ exp (-L/20) := by
  intro q wt N v₀
  let _ := sampleLaw_probability r d m
  have dpos := NeZero.pos d
  have hL : 100 ≤ L := by linarith
  have hs₀ : 0 < s := by linarith
  have hΓ' : Γ ≤ exp (L/2-250000*u) := (log_le_iff_le_exp hΓ₁).mp hΓ₂
  have ha := projection_budget (d := (d:ℝ)) (by positivity) hs₀ hs' (by linarith) hs
  have hf := fun x y h => (hfix x y h).2
  have hw := write_specialized J G hG hf ht hm hm' hu hd hr he ht' hs hs'
    hΓ hΓ₁ (by linarith) hc hR hR' hT hR₁
  have hf' := repair_fresh J G hG hf hu hd hr he hm hm' hs hs'
  obtain ⟨M,hmeas,hfix',heq⟩ := write_omissions J S G hS hG hfix c q
  have hpr := batch_projected (J := J) (N) M (fun i x => K x i) (fun i x => wt x i)
    hmeas (fun j hj x y _ => hfix' j hj x y)
    (fun j _ x => (mem_sphere_zero_iff_norm.mp (x j).1.property).le)
    (fun j hj => Or.inr ⟨fun _ => rfl,hfix' j hj⟩)
    hu hd hr he hm hm' hs hs' hR hR' ha.1 (by linarith [ha.2.1]) ha.2.2.1 heq
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((failure_pair hw (failure_pair hf' hpr)).trans ?_)
  · intro x hx hh
    obtain ⟨⟨hv,⟨h₁,h₂⟩,h₃,h₄,h₅⟩,hfr,hp⟩ := hh
    apply hx
    refine ⟨hp (fun i hi => ?_),?_⟩
    · have hh : wt x i ∈ Set.Icc 4 R := hv i hi
      rw [abs_of_nonneg ((by norm_num : (0:ℝ) ≤ 4).trans hh.1)]
      exact hh.2
    intro n δ I P w ρ hj hk h hρ hz ho hrow hacc
    have hop := ho.trans (exp_le_exp.mpr (show max (log d) (log r)/2-100000*u ≤
        L/2-100000*u by
          have : max (log d) (log r) ≤ L := max_le (by linarith) (by linarith)
          linarith))
    obtain ⟨hcol,hscore⟩ := repair_extend hu hj hz hacc.1 hacc.2.1 hacc.2.2
      (hfr ((hΓ x).trans hΓ') hop)
    exact write_change hu hd hr he hs₀ hs' ht ht' ht₀ hR hR' hΓ' h hk hρ ho
      (fun i _ => hrow i) hcol hscore (fun i hi => ite_eq_right hi)
      (fun i hi => by unfold v₀; rw [ite_eq_left hi]; exact hv i hi) h₁ h₂ h₃ h₄ h₅
  · apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_exp]
    repeat' apply log_pair_budget (by positivity) (by positivity)
    all_goals simp only [log_exp]; linarith


end CausalEraseGatesRaiseLinearAttentionRecall
