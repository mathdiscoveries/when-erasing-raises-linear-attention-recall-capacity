/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.ReadoutSpecialized
public import CausalEraseGatesRaiseLinearAttentionRecall.SampleCoherence

/-!
# Norm and coherence tests for the first memory
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {m r d : ℕ} [NeZero r] [NeZero d] {L u s : ℝ}

set_option maxHeartbeats 1000000 in
theorem main_statistics (I : Finset (Fin m))
    (hu : 1 ≤ u) (hd : 10000000*u ≤ log d) (hr : 10000000*u ≤ log r)
    (he : L = log r+log d) (hm : 0 < m) (hm' : log m ≤ L) (hm₀ : L-u ≤ log m)
    (hm₁ : (m:ℝ) ≤ (r:ℝ)*d) (hs : 10000*L ≤ s) (hs' : log s ≤ u) :
    let M := fun (x : Sample r d m) => writesOn I x
    let A := √(s/d)
    let R := √(s/r)
    (sampleLaw r d m).real {x | ¬ (
      (∀ i j, i ≠ j →
        |⟪(x i).1.val,(x j).1.val⟫_ℝ| ≤ A ∧ |⟪(x i).2.val,(x j).2.val⟫_ℝ| ≤ R) ∧
      ‖∑ j ∈ I, vecMulVec (x j).1.val (x j).1.val‖ ≤ exp (log r+10*u) ∧
      ‖M x‖ ≤ exp (max (log d) (log r)/2+6*u) ∧
      |((M x)ᵀ*M x).trace - (I.card:ℝ)| ≤ exp (L-2000000*u) ∧
      ∀ i ∈ I,
        ‖(M x).toEuclideanLin (x i).1.val‖ ≤ √((m:ℝ)/d)+exp (log r/2-1000*u) ∧
        ‖((M x)ᵀ).toEuclideanLin (x i).2.val‖ ≤ √((m:ℝ)/r)+exp (log d/2-1000*u) ∧
        ∀ j ∈ I, i ≠ j →
          |⟪(M x).toEuclideanLin (x i).1.val,(M x).toEuclideanLin (x j).1.val⟫_ℝ| ≤
            exp (log r-1000*u))} ≤ exp (-10*L) := by
  let _ := sampleLaw_probability r d m
  intro M A R
  have dpos := NeZero.pos d
  have rpos := NeZero.pos r
  have hp : 0 < (m:ℝ) := by positivity
  have hL : 100 ≤ L := by linarith
  have hL' : 10000000*u ≤ L := by linarith
  have hs₀ : 0 < s := by linarith
  have hk := projection_budget (d := (d:ℝ)) (by positivity) hs₀ hs' (by linarith : 1 ≤ L) hs
  have hv := projection_budget (d := (r:ℝ)) (by positivity) hs₀ hs' (by linarith : 1 ≤ L) hs
  obtain ⟨ha,ha',ha₀,_⟩ := main_frobenius_budget hu hL' hp hm' hm₀ hs₀ hs' hs
  obtain ⟨h1,h2,h3,h5,h6,_,h7,_⟩ := main_operator_budget hu hr hd he hp hm' hm₀
    (by positivity) (by positivity) hs₀ hs' hs

  obtain ⟨hf,_,_⟩ := main_tail_budget (r := (r:ℝ)) (d := (d:ℝ)) hL hs hp hm' (by positivity) (by linarith)
    (by positivity) (by linarith) ha₀ hk.2.2.2 hv.2.2.2

  let U := exp (max (log d) (log r)/2+5*u)
  have hU : U*s ≤ exp (max (log d) (log r)/2+6*u) := by
    unfold U
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) hs₀.ne',log_exp,log_exp]; linarith
  have hI : (I.card:ℝ) ≤ m := by exact_mod_cast (Finset.card_le_univ I).trans (by simp)
  have hId := div_le_div_of_nonneg_right hI (show 0 ≤ (d:ℝ) by positivity)
  have hIr := div_le_div_of_nonneg_right hI (show 0 ≤ (r:ℝ) by positivity)
  have hc := sample_coherence (r := r) (d := d) hm hm' (by linarith) hs hs'
  have hi := readout_specialized I hu hd hr he hm hm' hm₀ hm₁ hs hs'
  have ho := main_operator I h1 (hIr.trans h2) (hId.trans h3) s
  have hk' := keys_operator (r := r) I h5 (hId.trans h6) s
  have hf' := main_frobenius I hm₁ (exp_pos _) ha ha'
  have ha₁ : exp (L/2+10*u)*s ≤ exp (L-2000000*u) := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) hs₀.ne',log_exp,log_exp]; linarith
  have hx : 0 < (r:ℝ) := by positivity
  have hy : 0 < (d:ℝ) := by positivity
  have h₁ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  have h₂ : log ((r:ℝ)+d) ≤ 2*L := log_pair_budget hx hy (by linarith) (by linarith)
  have h₃ : log ((d:ℝ)+d) ≤ 2*L := log_pair_budget hy hy (by linarith) (by linarith)
  refine (measureReal_mono ?_).trans (((measureReal_union_le _ _).trans (add_le_add
    ((measureReal_union_le _ _).trans (add_le_add hc hi))
    ((measureReal_union_le _ _).trans (add_le_add hf'
      ((measureReal_union_le _ _).trans (add_le_add ho hk')))))).trans ?_)
  · intro x bad
    simp only [Set.mem_union,Set.mem_ofPred_eq]
    by_contra! hn
    exact bad ⟨hn.1.1,hn.2.2.2.le.trans ((add_le_add le_rfl hId).trans h7),
      hn.2.2.1.le.trans hU,hn.2.1.le.trans ha₁,hn.1.2⟩
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_exp]
  repeat' apply log_pair_budget (by positivity) (by positivity)
  all_goals first | linarith | (simp (disch := positivity) only [log_mul,log_exp]; linarith)
end CausalEraseGatesRaiseLinearAttentionRecall
