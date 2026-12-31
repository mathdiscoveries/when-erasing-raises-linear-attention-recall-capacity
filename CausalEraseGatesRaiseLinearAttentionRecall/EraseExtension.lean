/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.ExtendErase
public import CausalEraseGatesRaiseLinearAttentionRecall.EraseBatchReady
public import CausalEraseGatesRaiseLinearAttentionRecall.WriteExtension

/-!
# Causal extension and failure estimate for a symmetric erase correction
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
variable [NeZero r] [NeZero d] {s L u δ : ℝ}
local notation "X" => Sample r d m
local notation "Mat" => Matrix (Fin r) (Fin d) ℝ

variable {g : Schedule r d m} {p l a : List (Fin m)}
    (hg : Admissible true g) (hpl : ∀ i ∈ l, ∀ j ∈ p, j < i)
local notation "T" => l.toFinset
local notation "S" => (fun x => advance g p x 0)
local notation "Next" => (fun (f : Schedule r d m) x => advance f (p ++ l) x 0)
local notation "Weights" => (fun (f : Schedule r d m) (x : X) i =>
  ite (i ∈ T) (Prod.snd (f i (fun j => x (Subtype.val j)))) 0)

include hg hpl in
set_option maxHeartbeats 1800000 in
theorem erase_extension (hl : l.Nodup)
    (ha : a ⊆ p) {I J : Finset (Fin m)} (hI : I ⊆ p.toFinset) (hJ : J ⊆ p.toFinset)
    (C τ : ℝ) (D : ℕ) {η β : ℝ}
    (hu : 1 ≤ u) (hd : 10000000*u ≤ log d) (hdr : log d ≤ log r)
    (he : L = log r+log d) (hm : 0 < m) (hm' : log m ≤ L)
    (hs : 10000*L ≤ s) (hs' : log s ≤ u)
    (ht : 0 < l.toFinset.card) (ht' : log l.toFinset.card ≤ log r-5000000*u)
    (hη : 0 < η) (hη' : log η ≤ -14000000*u) (hη₀ : η ≤ 1/2)
    (hβ : β = s^2*d*(η/l.toFinset.card)) (hβ₁ : 0 < β) (hβ₂ : 2*β ≤ 1)
    (hb : log β ≤ -14000000*u) (hb' : log β + log l.toFinset.card - log d ≤ -13000000*u)
    (hb'' : 2*log β+log l.toFinset.card-log d ≤ -27000000*u) :
    let O := fun x => advance g a x 0
    let H := fun x => repairCut η (eraseCorrection I J C τ O S D x)
    ∃ f : Schedule r d m, Admissible true f ∧ (∀ i ∈ p, f i = g i) ∧
    (sampleLaw r d m).real {x | ¬ (
      ProjectedTests (Next f x) x T u s L ∧
      ∀ (n : ℕ) (δ : ℝ) (I P : Finset (Fin m)) (w : Fin m → ℝ) (ρ : Fin m → Fin m → ℝ),
      Disjoint P T → δ ∈ Set.Ioc (0:ℝ) (1/2) →
      (∀ i j, i ≠ j → |⟪V x i,V x j⟫_ℝ| ≤ √(s/r)) →
      StageBounds x I P (S x) w L u δ n → StageTests x I P (S x) w L u δ s →
      (∀ j ∈ T, ‖B (S x) x j‖^2 ≤ (1+δ/200)*m/r) →
      (∀ i j,
        (i ∈ T → (j ∈ T ∨ ‖B (S x) x j‖^2 ≤ (1+δ/100)*m/r) → |Y (S x) x i j| ≤ 1.5) ∧
        (i ∉ T → j ∈ T → ‖A (S x) x i-w i • V x i‖^2 ≤ (1+δ/100)*m/d →
          |Y (S x) x i j| ≤ 1.5 + |w i| * |⟪V x j,V x i⟫_ℝ|)) →
      (∀ i j, |ρ i j| ≤ 2) → (∀ i j, i ∈ T ∨ j ∈ T → ρ i j = 0) →
      (∀ i ∈ P, ‖A (S x*H x) x i‖ ≤ exp (log r/2-100000*u)) →
      (∀ i ∈ P, ∀ j ∈ P, |Y (S x*H x) x i j-ρ i j| ≤ exp (-100000*u)) →
      BatchChange x P T (S x) (Next f x) w (Weights f x) ρ L u)} ≤
      exp (-L/20) := by
  intro O H
  have hO : Measurable O := advance_measurable g a hg _ measurable_const
  have hS : Measurable S := advance_measurable g p hg _ measurable_const
  have hH : Measurable H := cut_measurable (erase_correction_measurable I J C τ O S D hO hS)
  have hfix : ∀ x y, (∀ i ∉ T, x i = y i) → S x = S y ∧ H x = H y := by
    intro x y h
    refine ⟨prefix_unchanged hpl y x (fun i hi => h i (by simpa using hi)),?_⟩
    exact history_fixed H (fun i hi x y hh => congrArg (repairCut η)
      (erase_history (D := D) (g := g) hpl ha hI hJ C τ i hi x y hh)) ht x y h
  have hext := erase_batch_ready S H l hS hH hfix
    (fun x => cut_symmetric (erase_correction_symmetric I J C τ O S D x))
    (fun _ => cut_size hη.le) hl rfl hu hd hdr he hm hm' hs hs' ht ht' hη hη' hη₀
    hβ hβ₁ hβ₂ hb hb' hb''
  obtain ⟨f,hf,hp,hw,hm₁⟩ := extend_erase hg hpl ha hI hJ C τ ⟨hη.le,hη₀⟩ β D
  refine ⟨f,hf,hp,?_⟩
  let _ := sampleLaw_probability r d m
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hext
  intro x hx h
  have hw' : Weights f x = fun i => if i ∈ T then 4 else 0 := by
    funext i
    by_cases hi : i ∈ T
    · dsimp only
      rw [ite_eq_left hi,ite_eq_left hi,hw i (List.mem_toFinset.mp hi)]
    simp [hi]
  apply hx
  have hmx := hm₁ x
  rw [← List.toFinset_card_of_nodup hl] at hmx
  rw [show Next f x = _ from hmx,hw']
  exact h

end CausalEraseGatesRaiseLinearAttentionRecall
