/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.LaterCap
public import CausalEraseGatesRaiseLinearAttentionRecall.LaterSpecialized
public import CausalEraseGatesRaiseLinearAttentionRecall.ListResult
public import CausalEraseGatesRaiseLinearAttentionRecall.RepairCut

/-!
# Later write corrections with the cutoff applied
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
set_option maxHeartbeats 1200000 in
theorem later_scaled
    (hu : 1 ≤ u) (hd : 10000000*u ≤ log d) (hr : 10000000*u ≤ log r)
    (he : L = log r+log d) (hm₁ : 0 < m) (hm' : log m ≤ L) (hm₀ : L-u ≤ log m)
    (hD : 1 ≤ D) (hD' : log (D+1:ℕ) ≤ u)
    (hδ : δ ∈ Set.Ioc (0:ℝ) (1/2)) (hδ' : 200000000*u ≤ δ*L)
    (ht : exp (-u) ≤ δ/100) (hD₁ : 20 ≤ (D:ℝ)*δ)
    (hμ : 1 ≤ μ) (hload : 2*(m:ℝ)*(L+log μ) ≤ (1-δ)*r*d)
    (hQ : 0 < Q) (hQ' : L = log Q) (hJ : 0 < J.card)
    (hs : 10000*L ≤ s) (hs' : log s ≤ u)
    {Γ : ℝ} (hΓ : 0 < Γ)
    (hΓ' : log Γ = 5000*u+log (1+(J.card:ℝ)*Q^(-δ/2)/μ)/2) :
    let τ := 1-10*(δ/100)
    let C := (1+δ/100)*m/d
    let G := fun (x : Sample r d m) =>
      repairCut Γ ((2:ℝ) • repairBatch J (fun _ => I) C τ S D x)
    (sampleLaw r d m).real {x | ¬ (
      (∀ i ∈ I, ‖W x i‖^2 ≤ C) →
      (∀ i ∈ I, ∀ p ∈ I, i ≠ p → |⟪W x i,W x p⟫_ℝ| ≤ exp (log r-50*u)) →
      (∀ i j, i ≠ j → |⟪K x i,K x j⟫_ℝ| ≤ √(s/d) ∧ |⟪V x i,V x j⟫_ℝ| ≤ √(s/r)) →
      ‖∑ j ∈ I, vecMulVec (K x j).ofLp (K x j).ofLp‖ ≤ exp (log r+10*u) →
      ‖G x‖ ≤ exp (max (log d) (log r)/2-100000*u) ∧
      (∀ l, ‖((G x)ᵀ).toEuclideanLin (V x l)‖ ≤ exp (log d/2-100000*u)) ∧
      (∀ p, ‖(G x).toEuclideanLin (K x p)‖ ≤ exp (log r/2-100000*u)) ∧
      (∀ p l, |⟪V x l,(G x).toEuclideanLin (K x p)⟫_ℝ -
        (if p ∈ I ∧ l ∈ J ∧ τ ≤ ⟪V x l,W x p⟫_ℝ then 2 else 0)| ≤ exp (-100000*u)))} ≤
        exp (-5*L) := by
  let _ := sampleLaw_probability r d m
  intro τ C G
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
  have hs₀ : 0 < s := by linarith
  have hk := projection_budget (d := (d:ℝ)) (by positivity) hs₀ hs' hL hs
  have hv := projection_budget (d := (r:ℝ)) (by positivity) hs₀ hs' hL hs
  have h₂ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have hcut := list_cutoff_test (N := (J.card:ℝ)*Q^(-δ/2)/μ) hs₀ hs'
    (by norm_num : (0:ℝ) < 2) hΓ (by linarith)
  obtain ⟨ha,hb',he',hf'⟩ := list_result_budget hu hd hr hs₀ hs' (by norm_num : (0:ℝ) < 2)
    (by linarith) hq hq' hp' hd' hk.1 hk.2.1 hv.1 hv.2.1
  have hi := later_specialized I J S hm hf hdis hD hτ hg (exp_pos _).le hcap hcost hn
    hu hd hr he hm₁ hm' hs hs' hN hN' hd' hq hq' (exp_pos (log r+10*u)) (log_exp _).le hg'
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hi
  intro x hx hh
  apply hx
  intro h₁ h₀ h₃ h₄
  have hv' (l) (i) (_ : i ∈ J) :
      |⟪V x l,V x i⟫_ℝ - (if i = l then 1 else 0)| ≤ √(s/r) := by
    by_cases h : i = l
    · subst i
      simp only [real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp (x l).2.property,
        ite_true,one_pow,sub_self,abs_zero]
      exact sqrt_nonneg _
    simpa [h] using (h₃ l i (Ne.symm h)).2
  obtain ⟨hsize,ho,hb₀,hc₀,hd₀⟩ := hh h₁ h₀ (fun i j hij => (h₃ i j hij).1) hv' h₄
  unfold G
  rw [cut_small (hsize.trans hcut)]
  refine ⟨ho.trans ha,fun l => (hb₀ l).trans hb',fun p => (hc₀ p).trans he',?_⟩
  intro p l
  have h := (hd₀ p l).trans hf'
  rw [← real_inner_comm (W x p) (V x l)] at h
  by_cases hp₀ : p ∈ I <;> by_cases hl₀ : l ∈ J <;>
    simpa only [hp₀,hl₀,true_and,false_and,ite_false,mul_ite,mul_one,mul_zero] using h
end CausalEraseGatesRaiseLinearAttentionRecall
