/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.EpochValues

/-!
# Simultaneous estimates for the incoming pairs in (3.7)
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

include hm hf hw hwf in
/-- All pairs with at least one fresh index. Setting the old weight to
zero on main indices gives the main-key clause of (3.7). -/
theorem epoch_scores {A : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 2*C*b ≤ (r:ℝ)*a^2)
    (hA : 0 < A) (he : 2*b ≤ (d:ℝ)*A^2) :
    (sampleLaw r d m).real {x | ¬ ∀ i j,
      (i ∈ J → |⟪V x j,W x i⟫_ℝ| ≤ A*‖U x j‖) ∧
      (i ∉ J → j ∈ J → ‖R x i‖^2 ≤ C →
        |⟪V x j,W x i⟫_ℝ| ≤ a + |w x i| * |⟪V x j,V x i⟫_ℝ|)} ≤
      (m:ℝ)*(m*(2*exp (-b))) := by
  let _ := sampleLaw_probability r d m
  apply failure_all
  intro i
  apply failure_all
  intro j
  by_cases hi : i ∈ J
  · simpa [hi]
      using (epoch_key J S hm hf hi j hA he)
  by_cases hj : j ∈ J
  · simpa [hi,hj]
      using (epoch_value J S hm hf w hw hwf hi hj ha hb hc)
  simp [hi,hj]
  positivity

include hm hf hw hwf in
/-- The finite form of (3.7) with a general threshold a. Row and column
bounds for the newly sampled indices are included for the induction. -/
theorem epoch_fresh {A B s : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 2*C*b ≤ (r:ℝ)*a^2)
    (hA : 0 < A) (he : 2*b ≤ (d:ℝ)*A^2) (hs : 0 ≤ s) (hB : A*√B ≤ a) :
    (sampleLaw r d m).real {x | ¬ (
      F x / d + s*(‖S x‖*√(F x))/d ≤ C →
      F x / r + s*(‖S x‖*√(F x))/r ≤ B →
      (∀ i ∈ J, ‖W x i‖^2 ≤ C ∧ ‖U x i‖^2 ≤ B) ∧
      ∀ i j,
        (i ∈ J → (j ∈ J ∨ ‖U x j‖^2 ≤ B) → |⟪V x j,W x i⟫_ℝ| ≤ a) ∧
        (i ∉ J → j ∈ J → ‖R x i‖^2 ≤ C →
          |⟪V x j,W x i⟫_ℝ| ≤ a + |w x i| * |⟪V x j,V x i⟫_ℝ|))} ≤
      J.card * (4 * exp (-s/4) + 4 * exp (-s/4)) + (m:ℝ)*(m*(2*exp (-b))) := by
  let _ := sampleLaw_probability r d m
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (failure_pair (epoch_images J S hm hf hs)
      (epoch_scores J S hm hf w hw hwf ha hb hc hA he))
  intro x hx hh
  apply hx
  intro hc' hb'
  have hu (i) (hi : i ∈ J) := (hh.1 i hi).2.trans hb'
  refine ⟨fun i hi => ⟨(hh.1 i hi).1.trans hc',hu i hi⟩,fun i j =>
    ⟨fun hi hj => ?_,(hh.2 i j).2⟩⟩
  have hj' := hj.elim (hu j) id
  have h := Real.sqrt_le_sqrt hj'
  rw [Real.sqrt_sq (norm_nonneg _)] at h
  exact ((hh.2 i j).1 hi).trans ((mul_le_mul_of_nonneg_left h hA.le).trans hB)
end CausalEraseGatesRaiseLinearAttentionRecall
