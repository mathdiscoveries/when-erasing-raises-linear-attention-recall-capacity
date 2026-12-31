/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.BatchProjected
public import CausalEraseGatesRaiseLinearAttentionRecall.EraseRepairSize
public import CausalEraseGatesRaiseLinearAttentionRecall.RepairExtend
public import CausalEraseGatesRaiseLinearAttentionRecall.EraseSpecialized
public import CausalEraseGatesRaiseLinearAttentionRecall.EraseOmissions
public import CausalEraseGatesRaiseLinearAttentionRecall.EraseChange
public import CausalEraseGatesRaiseLinearAttentionRecall.EraseLog

/-!
# A simultaneous erase transition and projected-value event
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

variable (S : Sample r d m → Matrix (Fin r) (Fin d) ℝ)
    (H : Sample r d m → Matrix (Fin d) (Fin d) ℝ)
    (l : List (Fin m)) (hS : Measurable S) (hH : Measurable H)
    (hfix : ∀ x y, (∀ i ∉ J, x i = y i) → S x = S y ∧ H x = H y)
    {η β : ℝ} (hh : ∀ x, (H x).IsHermitian) (hf : ∀ x, √(((H x)ᵀ*H x).trace) ≤ η)
    (hl : l.Nodup) (hj : l.toFinset = J)
include hS hH hfix hh hf hl hj in
set_option maxHeartbeats 2200000 in
theorem erase_batch_ready
    (hu : 1 ≤ u) (hd : 10000000*u ≤ log d) (hdr : log d ≤ log r)
    (he : L = log r+log d) (hm : 0 < m) (hm' : log m ≤ L)
    (hs : 10000*L ≤ s) (hs' : log s ≤ u)
    (ht : 0 < J.card) (ht' : log J.card ≤ log r-5000000*u)
    (hη : 0 < η) (hη' : log η ≤ -14000000*u) (hη₀ : η ≤ 1/2)
    (hβ : β = s^2*d*(η/J.card)) (hβ₁ : 0 < β) (hβ₂ : 2*β ≤ 1)
    (hb : log β ≤ -14000000*u) (hb' : log β + log J.card - log d ≤ -13000000*u)
    (hb'' : 2*log β+log J.card-log d ≤ -27000000*u) :
    let D := fun x => 1-(1-β/d) • cfc (fun z : ℝ => (1-z)^((1:ℝ)/J.card)) (H x)
    let f := fun (x : X) i =>
      (d:ℝ)*(d+2)/2*((x i).1.val ⬝ᵥ (D x *ᵥ (x i).1.val)) - (d:ℝ)/2*(D x).trace
    let b := fun x i => if f x i ∈ Set.Icc (0:ℝ) 1 then f x i else 0
    let N := fun x => l.foldl (fun R i =>
        R * (1 - b x i • vecMulVec (x i).1.val (x i).1.val) +
        (4:ℝ) • vecMulVec (x i).2.val (x i).1.val) (S x)
    (sampleLaw r d m).real {x | ¬ (
      ProjectedTests (N x) x J u s L ∧
      ∀ (n : ℕ) (δ : ℝ) (I P : Finset (Fin m)) (w : Fin m → ℝ) (ρ : Fin m → Fin m → ℝ),
      Disjoint P J → δ ∈ Set.Ioc (0:ℝ) (1/2) →
      (∀ i j, i ≠ j → |⟪V x i,V x j⟫_ℝ| ≤ √(s/r)) →
      StageBounds x I P (S x) w L u δ n → StageTests x I P (S x) w L u δ s →
      (∀ j ∈ J, ‖B (S x) x j‖^2 ≤ (1+δ/200)*m/r) →
      (∀ i j,
        (i ∈ J → (j ∈ J ∨ ‖B (S x) x j‖^2 ≤ (1+δ/100)*m/r) → |Y (S x) x i j| ≤ 1.5) ∧
        (i ∉ J → j ∈ J → ‖A (S x) x i-w i • V x i‖^2 ≤ (1+δ/100)*m/d →
          |Y (S x) x i j| ≤ 1.5 + |w i| * |⟪V x j,V x i⟫_ℝ|)) →
      (∀ i j, |ρ i j| ≤ 2) → (∀ i j, i ∈ J ∨ j ∈ J → ρ i j = 0) →
      (∀ i ∈ P, ‖A (S x*H x) x i‖ ≤ exp (log r/2-100000*u)) →
      (∀ i ∈ P, ∀ j ∈ P, |Y (S x*H x) x i j-ρ i j| ≤ exp (-100000*u)) →
      BatchChange x P J (S x) (N x) w (fun i => if i ∈ J then 4 else 0) ρ L u)} ≤
      exp (-L/20) := by
  intro D f b N
  let _ := sampleLaw_probability r d m
  have dpos := NeZero.pos d
  have hr := hd.trans hdr
  have hL : 100 ≤ L := by linarith
  have hs₀ : 0 < s := by linarith
  have hq : l.length = J.card := by rw [← hj,List.toFinset_card_of_nodup hl]
  have hd₀ : (0:ℝ) < d := by positivity
  have ht₀ : (0:ℝ) < J.card := by positivity
  have hd' : log d ≤ L := by linarith
  have hw := erase_specialized S H l hS hH hh hf hη₀ hl hq (fun x y h => by
    have hxy := hfix y x (fun i hi => h i (by simpa [← hj] using hi))
    exact hxy.symm) ht hβ hβ₂ hj hm hm' hu hd hr he ht' hs hs' hη.le hβ₁ hb''
  have hf' := repair_fresh J _ (factor_mul_measurable hS hH)
    (fun x y h => congrArg₂ (· * ·) (hfix x y h).1 (hfix x y h).2)
    hu hd hr he hm hm' hs hs'
  have hD : Measurable D := measurable_const.sub (product_root_measurable hH hh
    (fun x => (hf x).trans hη₀) β J.card)
  obtain ⟨M,k,hmeas,hfix',hk,heq⟩ := erase_omissions S D hS hD (fun x y h => by
    refine ⟨(hfix x y h).1,?_⟩
    unfold D
    rw [(hfix x y h).2]) hl hj
  have h₄ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  have hpr := batch_projected (J := J) N M k (fun _ _ => 4) hmeas hfix' hk
    (fun _ _ => Or.inl le_rfl) hu hd hr he hm hm' hs hs' (W := 4) (by norm_num)
    (by linarith) (α := 1) (by norm_num) (by rw [log_one]; linarith) (by
      rw [one_pow,mul_one]
      exact (log_le_log_iff hs₀ hd₀).mp (by linarith)) heq
  let g := 128 + 128*√((J.card:ℝ)/d)
  let E := √(2*β*(g*s+(J.card:ℝ)/d))
  have hg : 0 < g := by unfold g; positivity
  have hE : 0 < E := by unfold E; positivity
  have hE' : log E ≤ -6000000*u :=
    erase_displacement_budget hd₀ ht₀ hs₀ hg hβ₁ hu hs' hb hb' (covariance_budget hu ht₀ hd₀).2.2
  have ha := projection_budget hd₀ hs₀ hs' (by linarith) hs
  have hcost := erase_score_budget hu hd hd' hd₀ ht₀ (by linarith) hs₀ hs' ha.1 ha.2.1
    hβ₁ hb hE hE' (by positivity) (product_bias_budget hL hd₀ hd' hs)
  have hsh : β*J.card/d ≤ exp (-13000000*u) := by
    apply (log_le_iff_le_exp (by positivity)).mp
    rw [log_div (by positivity) hd₀.ne',log_mul hβ₁.ne' ht₀.ne']
    exact hb'
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((failure_pair hw (failure_pair hf' hpr)).trans ?_)
  · intro x hx hgood
    obtain ⟨hupdate,hfr,hp⟩ := hgood
    apply hx
    refine ⟨hp (fun _ _ => by norm_num),?_⟩
    intro n δ I P w ρ hjp hδ hc h htest hnew hscore hρ hz hcol hold
    have ho := htest.op
    rw [max_eq_right hdr] at ho
    have hrow (j) (hj' : j ∈ P) := stage_transpose_limit hu he hm hm' hδ htest hnew j
      (Finset.mem_union_left _ hj')
    obtain ⟨h₁,h₂,h₃⟩ := erase_repair_size hu he hd ((log_le_iff_le_exp hη).mp hη')
      (hf x) ho hrow
    have hgs := (repair_extend hu hjp hz h₃ hcol hold (hfr h₁ h₂)).2
    refine erase_change hu hd hdr he hs₀ hs' hE hE' ⟨hβ₁.le,by linarith⟩ hsh hm hm'
      hδ h htest hc hnew hscore hρ (fun i hi j => hz i j (.inl hi)) hgs ?_
    intro i j
    obtain ⟨h1,h2,h3,h4,h5⟩ := hupdate i j
    refine ⟨h1,h2,h3,h4,fun hb₀ => (h5 hb₀).trans ?_⟩
    split
    · exact hcost.1
    exact hcost.2
  · apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_exp]
    repeat' apply log_pair_budget (by positivity) (by positivity)
    all_goals simp only [log_exp]; linarith

end CausalEraseGatesRaiseLinearAttentionRecall
