/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.FlagSpecialized
public import CausalEraseGatesRaiseLinearAttentionRecall.LaterChecks
public import CausalEraseGatesRaiseLinearAttentionRecall.StageShrink
public import CausalEraseGatesRaiseLinearAttentionRecall.EraseBatchReady

/-!
# Conditional tests on the previous batch for the symmetric erase correction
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

variable {μ Q η : ℝ} {D : ℕ}
    (I : Finset (Fin m)) (S M : Sample r d m → Matrix (Fin r) (Fin d) ℝ)
    (hS : Measurable S)
    (hf : ∀ x y, (∀ i, i ∉ J → x i = y i) → S x = S y)
    (hdis : Disjoint I J)
include hS hf hdis in
set_option maxHeartbeats 1600000 in
theorem flag_ready
    (hu : 1 ≤ u) (hd : 10000000*u ≤ log d) (hr : 10000000*u ≤ log r)
    (he : L = log r+log d) (hm₁ : 0 < m) (hm' : log m ≤ L) (hm₀ : L-u ≤ log m)
    (hD : 1 ≤ D) (hD' : log (D+1:ℕ) ≤ u)
    (hδ : δ ∈ Set.Ioc (0:ℝ) (1/2)) (hδ' : 200000000*u ≤ δ*L)
    (ht : exp (-u) ≤ δ/100) (hD₁ : 20 ≤ (D:ℝ)*δ)
    (hμ : 1 ≤ μ) (hload : 2*(m:ℝ)*(L+log μ) ≤ (1-δ)*r*d)
    (hQ : 0 < Q) (hQ' : L = log Q) (hJ : 0 < J.card)
    (hs : 10000*L ≤ s) (hs' : log s ≤ u)
    (hdr : log d ≤ log r)
    (hN : log (1+(J.card:ℝ)*Q^(-δ/2)/μ) ≤ log d-29000000*u)
    (hη : 0 < η) (hη' : log η = (10000*u+log (1+(J.card:ℝ)*Q^(-δ/2)/μ)-log d)/2) :
    let τ := 1-10*(δ/100)
    let C := (1+δ/100)*m/d
    let H := fun (x : X) => repairCut η (eraseCorrection I J C τ S M D x)
    (sampleLaw r d m).real {x | ¬ (
      ∀ (O P : Finset (Fin m)) (v w : Fin m → ℝ),
      I ⊆ P → J ⊆ P →
      (∀ i j, i ≠ j → |⟪K x i,K x j⟫_ℝ| ≤ √(s/d) ∧ |⟪V x i,V x j⟫_ℝ| ≤ √(s/r)) →
      StageTests x I O (S x) v L u δ s → StageTests x I P (M x) w L u δ s →
      ProjectedTests (M x) x J u s L →
      (∀ i ∈ P, ‖A (M x*H x) x i‖ ≤ exp (log r/2-100000*u)) ∧
      (∀ i ∈ P, ∀ j ∈ P, |Y (M x*H x) x i j -
        (if i ∈ I ∧ j ∈ J ∧ τ ≤ Y (S x) x i j then 2 else 0)| ≤ exp (-100000*u)))}
        ≤ exp (-900*u) := by
  intro τ C H
  let _ := sampleLaw_probability r d m
  have dpos := NeZero.pos d
  have hd₀ : 0 < (d:ℝ) := by positivity
  have hμ₀ : 0 < μ := by linarith
  have hD₂ : log D ≤ u := (log_le_log (by exact_mod_cast (show 0 < D from hD))
    (by exact_mod_cast Nat.le_succ D)).trans hD'
  have ha := projection_budget hd₀ (by linarith : 0 < s) hs' (by linarith) hs
  have h := later_checks I J S hS hf hdis hu hd hr he hm₁ hm' hm₀ hD hD' hδ hδ'
    ht hD₁ hμ hload hQ hQ' hJ
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans h
  intro x hx hgood
  apply hx
  intro O P v w hi hj hc h₀ h₁ h₂
  have ho := h₁.op
  rw [max_eq_right hdr] at ho
  obtain ⟨ha₁,ha₂⟩ := hgood.2 h₀.main h₀.overlap
  obtain ⟨hb₁,hb₂⟩ := h₂ hdr (fun i j h => (hc i j h).2) I P w δ hδ hj h₁
  have hinner (i j : Fin m) : ⟪B (M x) x j,K x i⟫_ℝ = Y (M x) x i j := by
    dsimp only
    rw [← conjTranspose_eq_transpose_of_trivial,Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.adjoint_inner_left]
  have hh := flag_specialized (C := C) (τ := τ) I J P S M x hu hd ha.1 ha.2.1 hD hD₂
    (by positivity : 0 < (J.card:ℝ)*Q^(-δ/2)/μ) hN hη hη' hgood.1 ho hi hj ha₁ ha₂ h₀.main
    (fun i _ t _ h => (hc t i h).1) hb₁ hb₂ (fun t ht' l hl => by
      rw [hinner]; exact h₁.off hdr t (hi ht') l hl (.inr ht')) (fun j hj' i hi' hji => by
      rw [hinner]; exact h₁.off hdr i hi' j (hj hj') (.inl (Ne.symm hji))) (fun j hj' => by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [mem_sphere_zero_iff_norm.mp (x j).1.property,mul_one]
      exact stage_transpose_limit (J := ∅) hu he hm₁ hm' hδ h₁ (by simp) j
        (Finset.mem_union_left _ (hj hj')))
  refine ⟨fun i hi' => ?_, fun i hi' j hj' => ?_⟩
  · dsimp only
    rw [euclidean_mul]
    exact hh.2.1 i hi'
  dsimp only
  simp only [euclidean_mul,← real_inner_comm (x j).2.val ((S x).toEuclideanLin (x i).1.val)]
  exact hh.2.2 i hi' j hj'

end CausalEraseGatesRaiseLinearAttentionRecall
