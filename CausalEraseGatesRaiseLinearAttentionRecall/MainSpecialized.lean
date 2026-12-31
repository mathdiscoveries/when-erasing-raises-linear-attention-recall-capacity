/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.BlockBudget
public import CausalEraseGatesRaiseLinearAttentionRecall.MainFailure
public import CausalEraseGatesRaiseLinearAttentionRecall.RepairCapBudget
public import CausalEraseGatesRaiseLinearAttentionRecall.MainOmitted
public import CausalEraseGatesRaiseLinearAttentionRecall.BatchAll

/-!
# Main-phase list and score tests at the repair thresholds
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d m B D : ℕ} (main : Finset (Fin m)) 

variable [NeZero r] [NeZero d] {L u s δ R₀ : ℝ}
set_option maxHeartbeats 1500000 in
/-- Section 3.4. The block map is fixed before the sample is drawn.
Both list orientations, all scores and the column energies use this map. -/
theorem main_specialized
    (hu : 1 ≤ u) (hd : 10000000*u ≤ log d) (hr : 10000000*u ≤ log r)
    (he : L = log r+log d) (hm : 0 < m) (hm' : log m ≤ L) (hm₀ : L-u ≤ log m)
    (hm₁ : (m:ℝ) ≤ (r:ℝ)*d) (hs : 10000*L ≤ s) (hs' : log s ≤ u)
    (hb : 0 < B) (hb₁ : 62500*u ≤ log B) (hb₂ : log B ≤ 62501*u)
    (hD : 1 ≤ D) (hD' : log (D+1:ℕ) ≤ u)
    (hδ : δ ∈ Set.Ioc (0:ℝ) (1/2)) (hδ' : 200000000*u ≤ δ*L)
    (ht : exp (-u) ≤ δ/100) (hD₁ : 20 ≤ (D:ℝ)*δ) (hD₂ : ((D+1:ℕ):ℝ)*δ ≤ 22)
    (hR : L ≤ R₀) (hload : 2*(m:ℝ)*R₀ ≤ (1-δ)*r*d) :
    ∃ block : Fin m → Fin B,
    (∀ A : Finset (Fin B),
      (main \ (main.filter fun k => block k ∉ A)).card ≤ A.card * (m / B + 1)) ∧
    let τ := 1-10*(δ/100)
    let C := (1+δ/100)*m/d
    let keep := fun A : Finset (Fin B) => main.filter fun k => block k ∉ A
    let S := fun (x : Sample r d m) (i j : Fin m) =>
      (x j).2.val ⬝ᵥ (writesOn (keep {block i,block j}) x *ᵥ (x i).1.val)
    (sampleLaw r d m).real {x | ¬ (
      (∀ i ∈ main, ((main.erase i).filter fun j => τ ≤ S x i j).card < D) ∧
      (∀ i ∈ main, ((main.erase i).filter fun j => τ ≤ S x j i).card < D) ∧
      (∀ i ∈ main, ∀ j ∈ main, |S x i j| ≤ 1.5 ∧
        (∑ l, (writesOn (keep {block i,block j}) x *ᵥ (x i).1.val) l ^ 2) ≤ C) ∧
      (∀ i ∈ main, ∀ j ∈ main,
        |(x j).2.val ⬝ᵥ (writesOn main x *ᵥ (x i).1.val) -
          ((if i = j then 1 else 0) + S x i j)| ≤ exp (-20000*u)))} ≤
      2*exp (-L/10) := by
  have dpos := NeZero.pos d
  have rpos := NeZero.pos r
  have hp : 0 < (m:ℝ) := by positivity
  have hp' : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D from hD)
  have hL : 100 ≤ L := by linarith
  have hL' : 10000000*u ≤ L := by linarith
  have hs₀ : 0 < s := by linarith
  have hk := projection_budget (d := (d:ℝ)) (by positivity) hs₀ hs' (by linarith : 1 ≤ L) hs
  have hv := projection_budget (d := (r:ℝ)) (by positivity) hs₀ hs' (by linarith : 1 ≤ L) hs
  obtain ⟨ha,ha',ha₀,_⟩ := main_frobenius_budget hu hL' hp hm' hm₀ hs₀ hs' hs
  obtain ⟨h1,h2,h3,_,_,_,_,h4⟩ := main_operator_budget hu hr hd he hp hm' hm₀
    (by positivity) (by positivity) hs₀ hs' hs
  have h5 := deleted_size_budget hu hL' hm hm' hb hb₁ hD'
  have h6 := deleted_error_budget hu hr hd he (by positivity) hs₀ hs' hk.1 hk.2.1 hv.1 hv.2.1
  obtain ⟨h7,h8⟩ := block_enumeration_budget hu hL' hb hb₂ hD' hδ.1 hδ' hD₂
  obtain ⟨h9,h10,h11,h12,_,_,h13,h14,h15,_⟩ :=
    repair_cap_budget hδ (by linarith) hR (by positivity) (by positivity) hp hload
      (le_refl 0) (by positivity) hD₁ hp'
  have hd' : log D ≤ u := (log_le_log (y := ((D+1:ℕ):ℝ)) hp' (by exact_mod_cast Nat.le_succ D)).trans hD'
  obtain ⟨hw,hτ,_⟩ := repair_slack_budget hu ht hp hm₀ (by positivity) he hp' hd'
  obtain ⟨block,hsize,hblock⟩ := finite_main_lists (L := L) main hb hD hk.1 (by linarith [hk.2.2.1])
    hm₁ (exp_pos _) ha hs₀.le ha' h5 hv.1.le h6 h1 h2 h3 (h4.trans hw) h9 h10 h12 hτ
    h13 h14 h15
  obtain ⟨_,hq,hz⟩ := main_tail_budget (r := (r:ℝ)) (d := (d:ℝ)) hL hs hp hm' (by positivity) (by linarith)
    (by positivity) (by linarith) ha₀ hk.2.2.2 hv.2.2.2
  let _ := sampleLaw_probability r d m
  have hlist := hblock.trans (main_list_failure_budget hL hp hm' (by positivity)
    h7 h8 h11 (by positivity) hq (by positivity) hz)
  have homit := main_omitted (L := L) main block hsize hD hk.1 (by linarith [hk.2.2.1])
    hm₁ (exp_pos _) ha hs₀.le ha' h5 hv.1.le h6
  have hsmall := (log_le_log_iff (by positivity) (exp_pos (-L/10))).mp
    (hz.trans (by rw [log_exp]; linarith))
  refine ⟨block,hsize,?_⟩
  intro τ C keep S
  rw [two_mul]
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (failure_pair hlist (homit.trans hsmall))
  exact fun x hx hh => hx ⟨hh.1.1,hh.1.2.1,hh.1.2.2,hh.2⟩
end CausalEraseGatesRaiseLinearAttentionRecall
