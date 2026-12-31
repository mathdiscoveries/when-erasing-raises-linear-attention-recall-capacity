/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.LaterCap
public import CausalEraseGatesRaiseLinearAttentionRecall.CountSpecialized
public import CausalEraseGatesRaiseLinearAttentionRecall.LaterShort
public import CausalEraseGatesRaiseLinearAttentionRecall.ListFailure

/-!
# Simultaneous bounds on the lengths and total size of the later lists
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
theorem later_checks
    (hu : 1 ≤ u) (hd : 10000000*u ≤ log d) (hr : 10000000*u ≤ log r)
    (he : L = log r+log d) (hm₁ : 0 < m) (hm' : log m ≤ L) (hm₀ : L-u ≤ log m)
    (hD : 1 ≤ D) (hD' : log (D+1:ℕ) ≤ u)
    (hδ : δ ∈ Set.Ioc (0:ℝ) (1/2)) (hδ' : 200000000*u ≤ δ*L)
    (ht : exp (-u) ≤ δ/100) (hD₁ : 20 ≤ (D:ℝ)*δ)
    (hμ : 1 ≤ μ) (hload : 2*(m:ℝ)*(L+log μ) ≤ (1-δ)*r*d)
    (hQ : 0 < Q) (hQ' : L = log Q) (hJ : 0 < J.card) :
    let τ := 1-10*(δ/100)
    let C := (1+δ/100)*m/d
    let N := (J.card:ℝ)*Q^(-δ/2)/μ
    (sampleLaw r d m).real {x | ¬ (
      (∑ j ∈ J, ((dangerList D I (W x) C τ (x j).2).card:ℝ)) ≤ exp (1000*u)*(1+N) ∧
      ((∀ i ∈ I, ‖W x i‖^2 ≤ C) →
      (∀ i ∈ I, ∀ p ∈ I, i ≠ p → |⟪W x i,W x p⟫_ℝ| ≤ exp (log r-50*u)) →
      (∀ i ∈ I, (J.filter fun j => τ ≤ ⟪W x i,V x j⟫_ℝ).card < D) ∧
      (∀ j ∈ J, (I.filter fun i => τ ≤ ⟪W x i,V x j⟫_ℝ).card < D)))} ≤ exp (-900*u) := by
  let _ := sampleLaw_probability r d m
  intro τ C N
  have dpos := NeZero.pos d
  have rpos := NeZero.pos r
  have hp : 0 < (m:ℝ) := by positivity
  have hp' : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D from hD)
  have hL : 1 ≤ L := by linarith
  have hd' : log D ≤ u := (log_le_log (y := ((D+1:ℕ):ℝ)) hp' (by exact_mod_cast Nat.le_succ D)).trans hD'
  have hj : log J.card ≤ L := (log_le_log (by positivity)
    (show (J.card:ℝ) ≤ m by exact_mod_cast (Finset.card_le_univ J).trans (by simp))).trans hm'
  obtain ⟨hcost,hn,hN,hN',hq,hq'⟩ := later_cap_cost hQ hQ' hμ hu hδ.1 hδ'
    (by linarith) hp hm' (by positivity) hj
  obtain ⟨hτ,hg,hg',hcap,hcap'⟩ := later_cap_tests hu (by linarith) he hμ
    (by positivity) (by positivity) hp hm₀ hp' hd' hD₁ hδ ht hload
  have hI : (I.card:ℝ) ≤ m := by exact_mod_cast (Finset.card_le_univ I).trans (by simp)
  have hn' : (J.card:ℝ)*(I.card*exp (-((1+δ/2)*(L+log μ)))) ≤ N := by
    rw [mul_left_comm]
    exact (mul_le_mul hI hcost (by positivity) hp.le).trans hn
  have h₁ := count_specialized I J S hm hf hdis (D := D) (u := u) hτ hg hcap' hN hn'
  have h₂ := (later_short I J S hm hf hdis hD hτ hg (exp_pos _).le hcap).trans
    (list_count_failure hL hp hm' hg')
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (((measureReal_union_le _ _).trans (add_le_add h₁ h₂)).trans ?_)
  · intro x hx
    simp only [Set.mem_union,Set.mem_ofPred_eq]
    apply or_iff_not_imp_left.mpr
    intro h₃ h₄
    exact hx ⟨(lt_of_not_ge h₃).le,h₄⟩
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_exp]
  apply log_pair_budget (by positivity) (by positivity) <;> rw [log_exp] <;> linarith
end CausalEraseGatesRaiseLinearAttentionRecall
