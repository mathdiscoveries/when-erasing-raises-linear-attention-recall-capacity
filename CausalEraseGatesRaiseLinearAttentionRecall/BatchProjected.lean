/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.StageShrink
public import CausalEraseGatesRaiseLinearAttentionRecall.ProjectedSpecialized

public import CausalEraseGatesRaiseLinearAttentionRecall.ExtensionTests

/-!
# Projected values at the end of a batch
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

set_option maxHeartbeats 800000 in
theorem batch_projected
    (S : X → Mat) (M : Fin m → X → Mat)
    (k : Fin m → X → EuclideanSpace ℝ (Fin d)) (w : Fin m → X → ℝ)
    {α W : ℝ}
    (hm : ∀ j ∈ J, Measurable (M j))
    (hf : ∀ j ∈ J, ∀ x y, (x j).1 = (y j).1 → (∀ i, i ≠ j → x i = y i) → M j x = M j y)
    (hk : ∀ j ∈ J, ∀ x, ‖k j x‖ ≤ 1)
    (hmode : ∀ j ∈ J, 1 ≤ α ∨ ((∀ x, k j x = (x j).1.val) ∧
      ∀ x y, (∀ i, i ≠ j → x i = y i) → M j x = M j y))
    (hu : 1 ≤ u) (hd : 10000000*u ≤ log d) (_hr : 10000000*u ≤ log r)
    (he : L = log r+log d) (hm₀ : 0 < m) (hm' : log m ≤ L)
    (hs : 10000*L ≤ s) (hs' : log s ≤ u)
    (hw : 0 < W) (hw' : log W ≤ log d/2-30000*u)
    (ha : 0 < α) (ha' : log W + log α ≤ 4*u) (hb : s ≤ (d:ℝ)*α^2)
    (heq : ∀ j ∈ J, ∀ x, S x = M j x + w j x • vecMulVec (V x j).ofLp (k j x).ofLp) :
    (sampleLaw r d m).real {x | ¬ ((∀ j ∈ J, |w j x| ≤ W) → ProjectedTests (S x) x J u s L)} ≤
      exp (-50*L) := by
  let _ := sampleLaw_probability r d m
  by_cases hdr : log d ≤ log r
  · have h := projected_specialized J S M k w hm hf hk hmode hu hd hdr he hm₀ hm'
      hs hs' hw hw' ha ha' hb
    refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) h
    intro x hx
    exact fun ht => hx (by
      intro hv _ hc I P v δ hδ hj hS
      have ho := hS.op
      rw [max_eq_right hdr] at ho
      have hb' (j) (hjp : j ∈ P) :=
        stage_transpose_limit (J := ∅) hu he hm₀ hm' hδ hS (by simp) j
          (Finset.mem_union_left _ hjp)
      have hg (j) (hj' : j ∈ J) :=
        ht j hj' (heq j hj' x) (hv j hj') hS.low hS.high ho
      exact ⟨fun j h => (hg j h).1,fun j h t ht hjt =>
        (hg j h).2 t hjt.symm (hb' j (hj h)) (hb' t ht) (hc j t hjt)⟩)
  simp [hdr]
  exact (exp_pos _).le

end CausalEraseGatesRaiseLinearAttentionRecall
