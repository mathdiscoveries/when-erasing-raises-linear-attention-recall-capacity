/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.ReadoutBudget
public import CausalEraseGatesRaiseLinearAttentionRecall.MainReadouts

/-!
# Initial image and overlap bounds for the epoch induction
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {m r d : ℕ} [NeZero r] [NeZero d] {L u s : ℝ}

set_option maxHeartbeats 1000000 in
theorem readout_specialized (I : Finset (Fin m))
    (hu : 1 ≤ u) (hd : 10000000*u ≤ log d) (hr : 10000000*u ≤ log r)
    (he : L = log r+log d) (hm : 0 < m) (hm' : log m ≤ L) (hm₀ : L-u ≤ log m)
    (hm₁ : (m:ℝ) ≤ (r:ℝ)*d) (hs : 10000*L ≤ s) (hs' : log s ≤ u) :
    let M := fun (x : Sample r d m) i => (writesOn I x).toEuclideanLin (x i).1.val
    let V := fun (x : Sample r d m) i => ((writesOn I x)ᵀ).toEuclideanLin (x i).2.val
    (sampleLaw r d m).real {x | ¬ ∀ i ∈ I,
      ‖M x i‖ ≤ √((m:ℝ)/d)+exp (log r/2-1000*u) ∧
      ‖V x i‖ ≤ √((m:ℝ)/r)+exp (log d/2-1000*u) ∧
      ∀ j ∈ I, i ≠ j → |⟪M x i,M x j⟫_ℝ| ≤ exp (log r-1000*u)} ≤ exp (-15*L) := by
  let _ := sampleLaw_probability r d m
  intro M V
  have dpos := NeZero.pos d
  have rpos := NeZero.pos r
  have hp : 0 < (m:ℝ) := by positivity
  have hL : 100 ≤ L := by linarith
  have hL' : 10000000*u ≤ L := by linarith
  have hs₀ : 0 < s := by linarith
  have hk := projection_budget (d := (d:ℝ)) (by positivity) hs₀ hs' (by linarith : 1 ≤ L) hs
  have hv := projection_budget (d := (r:ℝ)) (by positivity) hs₀ hs' (by linarith : 1 ≤ L) hs
  obtain ⟨ha,ha',ha₀,_⟩ := main_frobenius_budget hu hL' hp hm' hm₀ hs₀ hs' hs
  obtain ⟨h1,h2,h3,_,_,_,_,h4⟩ := main_operator_budget hu hr hd he hp hm' hm₀
    (by positivity) (by positivity) hs₀ hs' hs

  obtain ⟨_,hq,_⟩ := main_tail_budget (r := (r:ℝ)) (d := (d:ℝ)) hL hs hp hm' (by positivity) (by linarith)
    (by positivity) (by linarith) ha₀ hk.2.2.2 hv.2.2.2
  have h₀ := main_readouts (L := L) I hk.1 (by linarith [hk.2.2.1]) hm₁ (exp_pos _)
    ha hs₀.le ha' h1 h2 h3 h4
  have hk' := readout_budget hu hr he (by positivity) hp hm'
  have hv' := readout_budget hu hd (show L = log d+log r by linarith) (by positivity) hp hm'
  have h₁ := readout_overlap_budget hu hr hd hk.1 hk.2.1 hs₀ hs' (by positivity) hk'.2
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (h₀.trans (readout_failure_budget hL hs hp hm' (by positivity) (by linarith)
      (by positivity) (by linarith) (by positivity) hq))
  intro x hx hh
  exact hx fun i hi => ⟨(hh i hi i hi).1.trans hk'.1,(hh i hi i hi).2.1.trans hv'.1,
    fun j hj hne => ((hh i hi j hj).2.2 hne).trans h₁⟩
end CausalEraseGatesRaiseLinearAttentionRecall
