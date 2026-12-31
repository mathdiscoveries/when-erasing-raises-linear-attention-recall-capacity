/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.LaterCap
public import CausalEraseGatesRaiseLinearAttentionRecall.LastRivals
public import CausalEraseGatesRaiseLinearAttentionRecall.EpochLog

/-!
# The last rival test at the rounded batch length
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d m D : ℕ} [NeZero r] [NeZero d]
    (I J : Finset (Fin m)) (S : Sample r d m → Matrix (Fin r) (Fin d) ℝ)
    (hm : Measurable S)
    (hf : ∀ x y, (∀ i, i ∉ J → x i = y i) → S x = S y)
    (hdis : Disjoint I J)
    {μ s L u δ Q : ℝ}
local notation "W" => (fun (x : Sample r d m) i => Matrix.toEuclideanLin (S x)
  (Subtype.val (Prod.fst (x i))))
local notation "V" => (fun (x : Sample r d m) j => Subtype.val (Prod.snd (x j)))
local notation "K" => (fun (x : Sample r d m) j => Subtype.val (Prod.fst (x j)))

include hm hf hdis in
theorem last_scaled
    (hu : 1 ≤ u) (hd : 10000000*u ≤ log d) (hr : 10000000*u ≤ log r)
    (he : L = log r+log d) (hm₁ : 0 < m) (hm' : log m ≤ L) (hm₀ : L-u ≤ log m)
    (hD : 1 ≤ D) (hD' : log (D+1:ℕ) ≤ u)
    (hδ : δ ∈ Set.Ioc (0:ℝ) (1/2)) (hδ' : 200000000*u ≤ δ*L)
    (ht : exp (-u) ≤ δ/100) (hD₁ : 20 ≤ (D:ℝ)*δ)
    (hμ : 1 < μ) (hload : 2*(m:ℝ)*(L+log μ) ≤ (1-δ)*r*d)
    (hQ : 1 < Q) (hQ' : L = log Q) (hJ : J.card = ⌈μ*Q^(δ/6)⌉₊) :
    let τ := 1-10*(δ/100)
    let C := (1+δ/100)*m/d
    (sampleLaw r d m).real {x | ¬ ((∀ i ∈ I, ‖W x i‖^2 ≤ C) →
      ∀ i ∈ I, ∀ j ∈ J, ⟪V x j,W x i⟫_ℝ < τ)} ≤ exp (-1000*u) := by
  let _ := sampleLaw_probability r d m
  intro τ C
  have dpos := NeZero.pos d
  have rpos := NeZero.pos r
  have hp : 0 < (m:ℝ) := by positivity
  have hp' : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D from hD)
  have hL : 1 ≤ L := by linarith
  have hd' : log D ≤ u := (log_le_log (y := ((D+1:ℕ):ℝ)) hp' (by exact_mod_cast Nat.le_succ D)).trans hD'
  obtain ⟨hτ,hg,_,_,hcap⟩ := later_cap_tests hu (by linarith) he hμ.le
    (by positivity) (by positivity) hp hm₀ hp' hd' hD₁ hδ ht hload
  have hI : (I.card:ℝ) ≤ m := by exact_mod_cast (Finset.card_le_univ I).trans (by simp)
  have hq : 0 < Q := by linarith
  have hmQ := (log_le_log_iff hp hq).mp (hm'.trans_eq hQ')
  have he' := last_batch_budget hQ hμ hmQ hδ.1 (congrArg (fun n : ℕ => (n:ℝ)) hJ)
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((last_rivals I J S hm hf hdis hτ hg hcap).trans ?_)
  · intro x hx hh
    apply hx
    intro hi i hi' j hj
    rw [real_inner_comm]
    exact hh hi i hi' j hj
  rw [hQ']
  refine le_trans ?_ (he'.trans ?_)
  · gcongr
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_rpow hq,log_exp,← hQ']
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
end CausalEraseGatesRaiseLinearAttentionRecall
