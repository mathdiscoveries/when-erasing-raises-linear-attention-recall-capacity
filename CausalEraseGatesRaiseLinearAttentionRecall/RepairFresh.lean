/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.EpochScores
public import CausalEraseGatesRaiseLinearAttentionRecall.FreshBudget

/-!
# Fresh score tests on correction matrices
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
    {s L u : ℝ}
local notation "K" => (fun (x : Sample r d m) j => Subtype.val (Prod.fst (x j)))
local notation "V" => (fun (x : Sample r d m) j => Subtype.val (Prod.snd (x j)))
local notation "W" => (fun (x : Sample r d m) i => Matrix.toEuclideanLin (S x) (K x i))
local notation "U" => (fun (x : Sample r d m) i => Matrix.toEuclideanLin (Matrix.transpose (S x)) (V x i))
local notation "F" => (fun (x : Sample r d m) => Matrix.trace (Matrix.transpose (S x)*S x))

include hm hf in
set_option maxHeartbeats 800000 in
/-- Apply the fresh tests with zero self weight to a matrix fixed
before J. This is used on the first write correction and on the old
state times the symmetric correction. -/
theorem repair_fresh
    (hu : 1 ≤ u) (hd : 10000000*u ≤ log d) (hr : 10000000*u ≤ log r)
    (he : L = log r+log d) (hm₀ : 0 < m) (hm' : log m ≤ L)
    (hs : 10000*L ≤ s) (hs' : log s ≤ u) :
    let C := exp (log r-100000*u)
    let B := exp (log d-100000*u)
    let a := exp (-15000*u)
    (sampleLaw r d m).real {x | ¬ (
      √(F x) ≤ exp (L/2-250000*u) →
      ‖S x‖ ≤ exp (L/2-100000*u) →
      (∀ i ∈ J, ‖W x i‖ ≤ exp (log r/2-15000*u)) ∧
      ∀ i j,
        (i ∈ J → (j ∈ J ∨ ‖U x j‖^2 ≤ B) → |⟪V x j,W x i⟫_ℝ| ≤ a) ∧
        (i ∉ J → j ∈ J → ‖W x i‖^2 ≤ C → |⟪V x j,W x i⟫_ℝ| ≤ a))} ≤
      exp (-L/10) := by
  let _ := sampleLaw_probability r d m
  intro C B a
  have dpos := NeZero.pos d
  have rpos := NeZero.pos r
  have hl : 100 ≤ L := by linarith
  have hs₀ : 0 < s := by linarith
  have hk := projection_budget (d := (d:ℝ)) (by positivity) hs₀ hs' (by linarith : 1 ≤ L) hs
  have h₁ := fresh_repair_tests (d := (d:ℝ)) (r := (r:ℝ)) hu
    (by positivity) (by positivity) hs₀ hs'
  have hJ : (J.card:ℝ) ≤ m := by exact_mod_cast J.card_le_univ.trans_eq (Fintype.card_fin m)
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((epoch_fresh J S hm hf (fun _ _ => 0) (fun _ => measurable_const)
      (fun _ _ _ => rfl) (exp_pos _) (by positivity) h₁.1 hk.1
      (by linarith [hk.2.2.1]) hs₀.le h₁.2).trans
      (fresh_failure_budget hl hs (by positivity) hm' hJ (by linarith)))
  intro x hx hh
  apply hx
  intro hF hH
  have hp : 0 ≤ F x := by
    simpa using (Matrix.posSemidef_conjTranspose_mul_self (S x)).trace_nonneg
  obtain ⟨h₂,h₃⟩ := hh
    (fresh_repair_energy hu (by positivity) he hs₀ hs' hp hF hH)
    (fresh_repair_energy hu (by positivity) (he.trans (add_comm _ _)) hs₀ hs' hp hF hH)
  refine ⟨fun i hi => ?_,fun i j => ⟨(h₃ i j).1,?_⟩⟩
  · have h := Real.sqrt_le_sqrt (h₂ i hi).1
    rw [Real.sqrt_sq (norm_nonneg _)] at h
    refine h.trans ?_
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_sqrt (by positivity),log_exp,log_exp]; linarith
  · simpa only [zero_smul,sub_zero,abs_zero,zero_mul,add_zero] using (h₃ i j).2
end CausalEraseGatesRaiseLinearAttentionRecall
