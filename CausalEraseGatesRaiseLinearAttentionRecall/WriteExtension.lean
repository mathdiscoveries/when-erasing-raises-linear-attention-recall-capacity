/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.ExtendWrite
public import CausalEraseGatesRaiseLinearAttentionRecall.WriteBatchReady
public import CausalEraseGatesRaiseLinearAttentionRecall.WriteLog

/-!
# Causal extension and failure estimate for a clipped write correction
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

variable {erase : Bool} {g : Schedule r d m} {p l a : List (Fin m)}
    (hg : Admissible erase g) (hpl : ∀ i ∈ l, ∀ j ∈ p, j < i)
local notation "T" => l.toFinset
local notation "S" => (fun x => advance g p x 0)
local notation "Next" => (fun (f : Schedule r d m) x => advance f (p ++ l) x 0)
local notation "Weights" => (fun (f : Schedule r d m) (x : X) i =>
  ite (i ∈ T) (Prod.snd (f i (fun j => x (Subtype.val j)))) 0)
omit [NeZero r] [NeZero d] in
/-- A correction known before every write in the batch does not use any
of its coordinates. Apply the history condition at the least index. -/
theorem history_fixed {α : Type} (G : X → α)
    (hf : ∀ i ∈ l, ∀ x y, (∀ j, j < i → x j = y j) → G x = G y)
    (ht : 0 < l.toFinset.card) (x y : X) (h : ∀ i ∉ T, x i = y i) : G x = G y := by
  have ht' := Finset.card_pos.mp ht
  apply hf (l.toFinset.min' ht') (List.mem_toFinset.mp (Finset.min'_mem _ _))
  exact fun j hj => h j (fun hmem => (Finset.min'_le _ _ hmem).not_gt hj)

include hg hpl in
set_option maxHeartbeats 1800000 in
theorem write_extension (hl : l.Nodup)
    (G₀ : X → Mat) (hG : Measurable G₀)
    (hf : ∀ i ∈ l, ∀ x y, (∀ j, j < i → x j = y j) → G₀ x = G₀ y)
    (hu : 1 ≤ u) (hd : 10000000*u ≤ log d) (hr : 10000000*u ≤ log r)
    (he : L = log r+log d) (hm : 0 < m) (hm' : log m ≤ L)
    (hs : 10000*L ≤ s) (hs' : log s ≤ u)
    (ht : 0 < l.toFinset.card) (ht' : log l.toFinset.card ≤ L-62500*u) (ht₀ : 5000000*u ≤ log l.toFinset.card)
    {Γ : ℝ} (hΓ : 0 < Γ) (hΓ₂ : log Γ ≤ L/2-250000*u)
    (ha : log (√((r:ℝ)*d)*Γ/l.toFinset.card) ≤ -124999*u ∨
      log (√((r:ℝ)*d)*Γ/l.toFinset.card) ≤ log d/2-10000000*u ∧
      log l.toFinset.card + 2*log (√((r:ℝ)*d)*Γ/l.toFinset.card) ≤ L-10000000*u) :
    let G := fun x => repairCut Γ (G₀ x)
    ∃ f : Schedule r d m, Admissible erase f ∧ (∀ i ∈ p, f i = g i) ∧
    (sampleLaw r d m).real {x | ¬ (
      ProjectedTests (Next f x) x T u s L ∧
      ∀ (n : ℕ) (δ : ℝ) (I P : Finset (Fin m)) (w : Fin m → ℝ) (ρ : Fin m → Fin m → ℝ),
      Disjoint P T → (∀ i j, i ≠ j → |⟪K x i,K x j⟫_ℝ| ≤ √(s/d)) →
      StageBounds x I P (S x) w L u δ n →
      (∀ i j, |ρ i j| ≤ 2) → (∀ i j, i ∈ T ∨ j ∈ T → ρ i j = 0) →
      ‖G x‖ ≤ exp (max (log d) (log r)/2-100000*u) →
      (∀ i, ‖B (G x) x i‖ ≤ exp (log d/2-100000*u)) →
      ((∀ j ∈ P, ‖B (G x) x j‖ ≤ exp (log d/2-100000*u)) ∧
       (∀ i ∈ P, ‖A (G x) x i‖ ≤ exp (log r/2-100000*u)) ∧
       ∀ i ∈ P, ∀ j ∈ P, |Y (G x) x i j-ρ i j| ≤ exp (-100000*u)) →
      BatchChange x P T (S x) (Next f x) w (Weights f x) ρ L u)} ≤ exp (-L/20) := by
  intro G
  have dpos := NeZero.pos d
  have rpos := NeZero.pos r
  have hQ : 0 < (r:ℝ)*d := by positivity
  have hL : L = log ((r:ℝ)*d) := by rw [log_mul (by positivity) (by positivity),he]
  obtain ⟨hR,hR',hT,_⟩ := write_weight_budget hd hQ (by positivity : (0:ℝ) < l.toFinset.card)
    (by linarith : 0 < s) hs' hu (hL ▸ ht') hΓ (by rwa [← hL])
  rw [← hL] at hT
  have hS : Measurable S := advance_measurable g p hg _ measurable_const
  have hb := write_batch_ready (J := T) S G hS (cut_measurable hG) (fun x y h =>
    ⟨prefix_unchanged hpl y x (fun i hi => h i (by simpa using hi)),
      congrArg (repairCut Γ) (history_fixed G₀ hf ht x y h)⟩)
    hu hd hr he hm hm' hs hs' ht (by linarith) ht₀ (fun _ => cut_size hΓ.le) hΓ hΓ₂
    rfl hR hR' hT le_rfl
  let c := 4 + s*(√((r:ℝ)*d)*Γ/l.toFinset.card)
  let q := (r:ℝ)*d/l.toFinset.card
  obtain ⟨f,hf',hp,hw,hm₁⟩ := extend_write hg hpl hl G₀ hG hf Γ c q
  refine ⟨f,hf',hp,?_⟩
  let _ := sampleLaw_probability r d m
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hb
  intro x hx h
  have hw' : Weights f x = fun i => if i ∈ T then
      c - q*((x i).2.val ⬝ᵥ (G x *ᵥ (x i).1.val)) else 0 := by
    funext i
    by_cases hi : i ∈ T
    · dsimp only
      rw [ite_eq_left hi,ite_eq_left hi,hw i (List.mem_toFinset.mp hi)]
    simp [hi]
  apply hx
  rw [show Next f x = _ from hm₁ x,hw']
  exact h

end CausalEraseGatesRaiseLinearAttentionRecall
