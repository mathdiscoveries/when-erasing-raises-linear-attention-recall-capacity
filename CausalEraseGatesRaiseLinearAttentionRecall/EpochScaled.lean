/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.RepairCapBudget
public import CausalEraseGatesRaiseLinearAttentionRecall.FreshBudget
public import CausalEraseGatesRaiseLinearAttentionRecall.EpochScores

/-!
# Fresh readouts with a reserve for later perturbations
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
    {s L u δ μ : ℝ}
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
set_option maxHeartbeats 600000 in
/-- Fresh rows and residual columns start with half the available slack,
leaving room for the next updates. -/
theorem epoch_scaled
    (hu : 1 ≤ u) (hd : 10000000*u ≤ log d) (hr : 10000000*u ≤ log r)
    (he : L = log r+log d) (hm₁ : 0 < m) (hm' : log m ≤ L)
    (hδ : δ ∈ Set.Ioc (0:ℝ) (1/2)) (hμ : 1 ≤ μ)
    (hload : 2*(m:ℝ)*(L+log μ) ≤ (1-δ)*r*d) (hs : 10000*L ≤ s) :
    let M := (1+δ/200)*m
    let C := (1+δ/100)*m/d
    (sampleLaw r d m).real {x | ¬ (
      F x + s*(‖S x‖*√(F x)) ≤ M →
      (∀ i ∈ J, ‖W x i‖^2 ≤ M/d ∧ ‖U x i‖^2 ≤ M/r) ∧
      ∀ i j,
        (i ∈ J → (j ∈ J ∨ ‖U x j‖^2 ≤ (1+δ/100)*m/r) → |⟪V x j,W x i⟫_ℝ| ≤ 1.5) ∧
        (i ∉ J → j ∈ J → ‖R x i‖^2 ≤ C →
          |⟪V x j,W x i⟫_ℝ| ≤ 1.5 + |w x i| * |⟪V x j,V x i⟫_ℝ|))} ≤
      exp (-L/10) := by
  let _ := sampleLaw_probability r d m
  intro M C
  have dpos := NeZero.pos d
  have rpos := NeZero.pos r
  have hp : 0 < (m:ℝ) := by positivity
  have hL : 100 ≤ L := by linarith
  obtain ⟨_,_,_,_,_,_,h₁,h₂,h₃,h₄⟩ := repair_cap_budget (L := L) hδ (by linarith)
    (by linarith [log_nonneg hμ]) (by positivity) (by positivity) hp hload
    (le_refl 0) (by positivity) (D := 20/δ) (by rw [div_mul_cancel₀ _ hδ.1.ne'])
    (div_pos (by norm_num) hδ.1)
  have hm₂ : M ≤ (1+δ/100)*m := by
    unfold M
    exact mul_le_mul_of_nonneg_right (by linarith [hδ.1]) hp.le
  have hm₃ : (J.card:ℝ) ≤ m := by exact_mod_cast (Finset.card_le_univ J).trans (by simp)
  have h₅ := epoch_images J S hm hf (show 0 ≤ s by linarith)
  have h₆ := epoch_scores J S hm hf w hw hwf (by norm_num : (0:ℝ) < 1.5)
    (by linarith) h₄ h₁ (by linarith)
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((failure_pair h₅ h₆).trans (fresh_failure_budget hL hs hp hm' hm₃ le_rfl))
  intro x hx hh
  apply hx
  intro h
  have hi (i) (hi : i ∈ J) : ‖W x i‖^2 ≤ M/d ∧ ‖U x i‖^2 ≤ M/r := by
    obtain ⟨ha,hb⟩ := hh.1 i hi
    rw [← add_div] at ha hb
    exact ⟨ha.trans (div_le_div_of_nonneg_right h (by positivity)),
      hb.trans (div_le_div_of_nonneg_right h (by positivity))⟩
  refine ⟨hi,fun i j => ⟨fun hij hj => ?_,(hh.2 i j).2⟩⟩
  have hj' := hj.elim (fun h' => (hi j h').2.trans
    (div_le_div_of_nonneg_right hm₂ (by positivity))) id
  have h' := sqrt_le_sqrt hj'
  rw [sqrt_sq (norm_nonneg _)] at h'
  exact ((hh.2 i j).1 hij).trans ((mul_le_mul_of_nonneg_left h' h₁.le).trans h₃)
end CausalEraseGatesRaiseLinearAttentionRecall
