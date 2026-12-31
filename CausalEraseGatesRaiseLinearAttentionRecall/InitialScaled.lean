/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.InitialSpecialized
public import CausalEraseGatesRaiseLinearAttentionRecall.ListResult
public import CausalEraseGatesRaiseLinearAttentionRecall.MainStatistics
public import CausalEraseGatesRaiseLinearAttentionRecall.RepairCut

/-!
# Initial correction at the first Frobenius cutoff
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d m B D : ℕ} (main : Finset (Fin m)) (block : Fin m → Fin B)
variable [NeZero r] [NeZero d] {L u s δ R₀ c : ℝ}
local notation "K" => (fun (x : Sample r d m) i => Subtype.val (Prod.fst (x i)))
local notation "V" => (fun (x : Sample r d m) i => Subtype.val (Prod.snd (x i)))

set_option maxHeartbeats 1600000 in
theorem initial_scaled
    (hu : 1 ≤ u) (hd : 10000000*u ≤ log d) (hr : 10000000*u ≤ log r)
    (he : L = log r+log d) (hm : 0 < m) (hm' : log m ≤ L)
    (hs : 10000*L ≤ s) (hs' : log s ≤ u)
    (hb : 0 < B) (hb₂ : log B ≤ 62501*u)
    (hD : 1 ≤ D) (hD' : log (D+1:ℕ) ≤ u)
    (hδ : δ ∈ Set.Ioc (0:ℝ) (1/2)) (hδ' : 200000000*u ≤ δ*L)
    (hD₁ : 20 ≤ (D:ℝ)*δ)
    (hR : L ≤ R₀) (hload : 2*(m:ℝ)*R₀ ≤ (1-δ)*r*d)
    (hc : 0 ≤ c) (hc' : c ≤ (δ/100)^2/2) (hcu : c*L = 1000000*u) :
    let τ := 1-10*(δ/100)
    let C := (1+δ/100)*m/d
    let keep := fun A : Finset (Fin B) => main.filter fun k => block k ∉ A
    let S := fun (x : Sample r d m) (i j : Fin m) =>
      (x j).2.val ⬝ᵥ (writesOn (keep {block i,block j}) x *ᵥ (x i).1.val)
    let G := fun (x : Sample r d m) =>
      repairCut (exp (L/2-250000*u)) (initialCorrection main block C τ (δ/100) D x)
    (sampleLaw r d m).real {x | ¬ (
      (∀ i ∈ main, ((main.erase i).filter fun j => τ ≤ S x i j).card < D) →
      (∀ i ∈ main, ((main.erase i).filter fun j => τ ≤ S x j i).card < D) →
      (∀ i ∈ main, ∀ j ∈ main,
        (∑ l, (writesOn (keep {block i,block j}) x *ᵥ (x i).1.val) l ^ 2) ≤ C) →
      ‖∑ j ∈ main, vecMulVec (K x j).ofLp (K x j).ofLp‖ ≤ exp (log r+10*u) →
      (∀ i j, i ≠ j →
        |⟪K x i,K x j⟫_ℝ| ≤ √(s/d) ∧ |⟪V x i,V x j⟫_ℝ| ≤ √(s/r)) →
      ‖G x‖ ≤ exp (max (log d) (log r)/2-100000*u) ∧
      (∀ l, ‖((G x)ᵀ).toEuclideanLin (V x l)‖ ≤ exp (log d/2-100000*u)) ∧
      (∀ p ∈ main, ‖(G x).toEuclideanLin (K x p)‖ ≤ exp (log r/2-100000*u)) ∧
      (∀ p ∈ main, ∀ l ∈ main,
        |⟪V x l,(G x).toEuclideanLin (K x p)⟫_ℝ -
          ((if p ≠ l ∧ τ ≤ S x p l then 2 else 0) -
            (if p = l ∧ S x p l ≤ -(δ/100) then 2 else 0))| ≤ exp (-100000*u)))} ≤ exp (-50*L) := by
  intro τ C keep S G
  let _ := sampleLaw_probability r d m
  have dpos := NeZero.pos d
  have rpos := NeZero.pos r
  have hp : 0 < (m:ℝ) := by positivity
  have hp' : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D from hD)
  have hL : 1 ≤ L := by linarith
  have hs₀ : 0 < s := by linarith
  have hk := projection_budget (d := (d:ℝ)) (by positivity) hs₀ hs' hL hs
  have hv := projection_budget (d := (r:ℝ)) (by positivity) hs₀ hs' hL hs
  have hd' : log D ≤ u := (log_le_log (y := ((D+1:ℕ):ℝ)) hp' (by exact_mod_cast Nat.le_succ D)).trans hD'
  let g := (1+δ/2)*R₀
  let N := exp (L-1000000*u)
  let q := exp (-1000000*u)
  let T := 2*((B:ℝ)^2+B)
  obtain ⟨h1,h2,_,_,h3,h4,_⟩ :=
    repair_cap_budget hδ (by linarith) hR (by positivity) (by positivity) hp hload hc hc' hD₁ hp'
  have hδ₀ := hδ.1
  have hτ : 0 < τ := by unfold τ; linarith
  have htc : 2*C*g ≤ r*τ^2 := by
    refine le_trans ?_ h3
    unfold C g
    gcongr
    linarith
  have hg : (m:ℝ)*exp (-g) ≤ q := by
    apply (log_le_log_iff (by positivity) (exp_pos _)).mp
    unfold g
    rw [log_mul hp.ne' (by positivity),log_exp,log_exp]
    linarith [mul_le_mul_of_nonneg_left hR hδ₀.le]
  have how : exp (-(c*L)) ≤ q := by unfold q; rw [hcu,neg_mul]
  have hn : (m:ℝ)*q ≤ N := by
    unfold N q
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul hp.ne' (by positivity),log_exp,log_exp]; linarith
  have hN : log (1+N) ≤ L-990000*u := by
    unfold N
    apply log_pair_budget (by positivity) (by positivity)
    · rw [log_one]; linarith
    rw [log_exp]; linarith
  have hq : log q ≤ -990000*u := by unfold q; rw [log_exp]; linarith
  have hT : log T ≤ 125010*u := by
    unfold T
    rw [log_mul (by positivity) (by positivity)]
    have hz : log ((B:ℝ)^2+B) ≤ 125009*u := by
      apply log_pair_budget (by positivity) (by positivity)
      · rw [log_pow,Nat.cast_ofNat]; linarith
      linarith
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hcut := list_cutoff_test (N := N) hs₀ hs' (show 0 < T by unfold T; positivity)
    (exp_pos (L/2-250000*u)) (by rw [log_exp]; linarith)
  obtain ⟨ha,hb',he',hf⟩ := list_result_budget hu hd hr hs₀ hs' (by unfold T; positivity)
    hT (exp_pos _) hq hp' hd' hk.1 hk.2.1 hv.1 hv.2.1
  have hi := initial_specialized main block C τ (δ/100) hD hτ h2 htc (by positivity)
    (mul_nonneg hc (by linarith)) h4 hg how hn hu hd hr he hm hm' hs hs'
    (exp_pos _) hN hd' (exp_pos _) hq (exp_pos (log r+10*u)) (log_exp _).le hb (by linarith)
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hi
  intro x hx hh
  apply hx
  intro h₁ h₂ h₃ h₄ h₅
  have hv' (l) (_ : l ∈ main) (i) (_ : i ∈ main) :
      |⟪V x l,V x i⟫_ℝ - (if i = l then 1 else 0)| ≤ √(s/r) := by
    by_cases h : i = l
    · subst i
      simp only [real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp (x l).2.property,
        ite_true,one_pow,sub_self,abs_zero]
      exact sqrt_nonneg _
    simpa [h] using (h₅ l i (Ne.symm h)).2
  obtain ⟨hsize,ho,hb₀,hc₀,hd₀⟩ := hh h₁ h₂
    (fun i hi' j hj => (readout_energy _ (x i).1).symm.le.trans (h₃ i hi' j hj))
    h₄ (fun i _ j hij => (h₅ i j hij).1) hv'
  unfold G
  rw [cut_small (hsize.trans hcut)]
  refine ⟨ho.trans ha,fun l => (hb₀ l).trans hb',fun p hp₀ => (hc₀ p hp₀).trans he',?_⟩
  intro p hp₀ l hl
  simpa only [mul_ite,mul_one,mul_zero] using (hd₀ p hp₀ l hl).trans hf
end CausalEraseGatesRaiseLinearAttentionRecall
