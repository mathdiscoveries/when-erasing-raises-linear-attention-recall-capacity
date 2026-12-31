/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.InitialExtension
public import CausalEraseGatesRaiseLinearAttentionRecall.LaterWriteExtension
public import CausalEraseGatesRaiseLinearAttentionRecall.LaterEraseExtension
public import CausalEraseGatesRaiseLinearAttentionRecall.ChainFresh
public import CausalEraseGatesRaiseLinearAttentionRecall.EpochTypes
public import CausalEraseGatesRaiseLinearAttentionRecall.EpochLog

/-!
# Choosing the causal mechanism and assembling a single schedule
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d m : ℕ}
local notation "K" => (fun (x : Sample r d m) i => Subtype.val (Prod.fst (x i)))
local notation "V" => (fun (x : Sample r d m) i => Subtype.val (Prod.snd (x i)))
local notation "A" => (fun (M : Matrix (Fin r) (Fin d) ℝ) (x : Sample r d m) i =>
  Matrix.toEuclideanLin M (K x i))
local notation "B" => (fun (M : Matrix (Fin r) (Fin d) ℝ) (x : Sample r d m) i =>
  Matrix.toEuclideanLin (Matrix.transpose M) (V x i))
local notation "F" => (fun (M : Matrix (Fin r) (Fin d) ℝ) => Matrix.trace (Matrix.transpose M*M))
local notation "Y" => (fun (M : Matrix (Fin r) (Fin d) ℝ) (x : Sample r d m) i j =>
  inner ℝ (V x j) (A M x i))


open MeasureTheory
variable [NeZero r] [NeZero d] {s L u δ : ℝ}
local notation "X" => Sample r d m
local notation "Mat" => Matrix (Fin r) (Fin d) ℝ


variable {E D b : ℕ} {erase : Bool} {p l : ℕ → List (Fin m)}
  {a : Fin m → ℕ} {μ c Q : ℝ} (hp : ∀ n i, i ∈ (p n).toFinset ↔ a i ≤ n)
  (hj : ∀ n i, i ∈ (l n).toFinset ↔ a i = n+1)
  (hpl : ∀ n, ∀ i ∈ l n, ∀ j ∈ p n, j < i)
  (block : Fin m → Fin b)
local notation "S" => (fun (g : Schedule r d m) (n : ℕ) (x : X) => advance g (p n) x 0)
local notation "U" => (fun (g : Schedule r d m) (n : ℕ) (x : X) (i : Fin m) =>
  ite (a i = n+1) (Prod.snd (g i (fun j => x (Subtype.val j)))) 0)
local notation "W" => (fun (g : Schedule r d m) (n : ℕ) (x : X) (i : Fin m) =>
  ite (0 < a i ∧ a i ≤ n) (Prod.snd (g i (fun j => x (Subtype.val j)))) 0)


local notation "J" => (fun (n : ℕ) => List.toFinset (l n))
local notation "P" => (fun (n : ℕ) => List.toFinset (p n))

local notation "MainSet" => List.toFinset (p 0)
local notation "Init" => (fun x => repairCut (exp (L/2-250000*u))
  (initialCorrection MainSet block ((1+δ/100)*m/d) (1-10*(δ/100)) (δ/100) D (x : Sample r d m)))
local notation "Check" => (fun (n : ℕ) (O M₁ N : X → Mat) (v : X → Fin m → ℝ) =>
  ExtensionTests MainSet (P n) (J n) M₁ N v L u δ s
    (ite (n = 0) (InitialTests MainSet Init u) (LaterTests MainSet (J (n-1)) O M₁ L u δ s)))

include hp hj hpl in
set_option maxHeartbeats 2800000 in
theorem assemble_schedule
    (hu : 1 ≤ u) (hd : 10000000*u ≤ log d) (hr : 10000000*u ≤ log r)
    (he : L = log r+log d) (hm₁ : 0 < m) (hm' : log m ≤ L) (hm₀ : L-u ≤ log m)
    (hD : 1 ≤ D) (hD' : log (D+1:ℕ) ≤ u)
    (hδ : δ ∈ Set.Ioc (0:ℝ) (1/2)) (hδ' : 200000000*u ≤ δ*L)
    (ht : exp (-u) ≤ δ/100) (hD₁ : 20 ≤ (D:ℝ)*δ)
    (hμ : 1 < μ) (hload : 2*(m:ℝ)*(L+log μ) ≤ (1-δ)*r*d)
    (hQ : 1 < Q) (hQ' : L = log Q)
    (hs : 10000*L ≤ s) (hs' : log s ≤ u)
    (hμ' : 5000000*u ≤ log μ) (hu' : u = c*log Q/1000000)
    (hr₂ : 2 ≤ r) (hd₂ : 2 ≤ d)
    (hμ₀ : μ = √(if erase ∧ d < r then max (d:ℝ) ((r:ℝ)/d) else (r:ℝ)))
    (hn : (p 0).Nodup) (hap : ∀ n, p (n+1) = p n ++ l n)
    (hl : ∀ n, (l n).Nodup)
    (hz : (m:ℝ)*Q^(-c/8) ≤ (J 0).card)
    (hsize : ∀ n, n < E → μ*Q^(δ/6) ≤ ((J n).card:ℝ) ∧
      ((J n).card:ℝ) ≤ m*Q^(-c/16))
    (hratio : ∀ n, n+1 < E → ((J n).card:ℝ) ≤ 2*Q^(δ/24)*(J (n+1)).card) :
    ∃ g : Schedule r d m, Admissible erase g ∧ (∀ x, S g 0 x = writesOn MainSet x) ∧
      ∀ n, n < E → (sampleLaw r d m).real
        {x | ¬ Check n (S g (n-1)) (S g n) (S g (n+1)) (U g n) x} ≤ exp (-500*u) := by
  have hQ₀ : 0 < Q := by linarith
  have hm : 0 < (m:ℝ) := by positivity
  have hμ₁ : 0 < μ := by linarith
  have hδ₀ : 200000000*u ≤ δ*log Q := hQ' ▸ hδ'
  have hbounds (n) (h : n < E) := log_batch_size hQ₀ hm hμ₁ hu' hδ₀ hu
    (by rwa [← hQ']) (by rwa [← hQ']) (hsize n h).1 (hsize n h).2
  refine schedule_chain hp hn (fun n o t y v => (sampleLaw r d m).real
    {x | ¬ Check n o t y v x} ≤ exp (-500*u)) ?_
  intro n hne g hg
  obtain ⟨htp,ht₁,_,ht₂,ht₃⟩ := hbounds n hne
  have ht₀ : 0 < (J n).card := by exact_mod_cast htp
  rw [← hQ'] at ht₂ ht₃
  have hwt (f : Schedule r d m) : U f n = fun x i =>
      if i ∈ J n then (f i (fun j => x j.val)).2 else 0 := by
    funext x i
    simp only [hj n i]
  have hnext (f : Schedule r d m) : S f (n+1) = fun x => advance f (p n ++ l n) x 0 := by
    funext x
    dsimp only
    rw [hap]
  cases n with
  | zero =>
    obtain ⟨f,hf,h₁,h₂⟩ := initial_extension hg (hpl 0) (hl 0) block D δ
      hu hd hr he hm₁ hm' hs hs' ht₀ ht₂ (ht₃ hz)
    refine ⟨f,hf,h₁,?_⟩
    rw [hwt,hnext]
    exact h₂
  | succ n =>
    have ha : p n ⊆ p (n+1) := by rw [hap]; exact List.subset_append_left _ _
    have hi : MainSet ⊆ P (n+1) := fun i hi => (hp _ i).mpr
      (((hp 0 i).mp hi).trans (Nat.zero_le _))
    have hj' : J n ⊆ P (n+1) := fun i hi => (hp _ i).mpr ((hj n i).mp hi).le
    have hdis : Disjoint MainSet (J n) := by
      refine Finset.disjoint_left.mpr ?_
      intro i h₁ h₂
      have := (hp 0 i).mp h₁
      have := (hj n i).mp h₂
      omega
    have hp₁ := (hbounds n (by omega)).1
    have hp₀ : 0 < (J n).card := by exact_mod_cast hp₁
    have hN := (log_flag_budget hQ₀ hμ₁ htp hp₁ hu hδ₀ ht₁ (hratio n hne)).2.2
    rcases le_or_gt ((r:ℝ)/μ) ((J (n+1)).card:ℝ) with hlong | hshort
    · obtain ⟨f,hf,h₁,h₂⟩ := later_write_extension hg (hpl (n+1)) ha hi hj' hdis
        (chain_fixed hpl g n) (hl (n+1))
        hu hd hr he hm₁ hm' hm₀ hD hD' hδ hδ' ht hD₁ hμ.le hload hQ₀ hQ' hp₀ hs hs'
        ht₀ hN hμ' hu' ht₂ (by linarith) hlong
      refine ⟨f,hf,h₁,?_⟩
      rw [hwt,hnext]
      exact h₂
    obtain ⟨he',hdr,h₁,h₂,_⟩ := short_epoch hr₂ hd₂ erase hμ₀ hQ.le hδ.1
      (hsize (n+1) hne).1 hshort
    subst erase
    have hdr' := log_le_log (by positivity : (0:ℝ) < d)
      (by exact_mod_cast hdr.le : (d:ℝ) ≤ r)
    obtain ⟨f,hf,h₃,h₄⟩ := later_erase_extension hg (hpl (n+1)) ha hi hj' hdis
      (chain_fixed hpl g n) (hl (n+1))
      hu hd hr he hm₁ hm' hm₀ hD hD' hδ hδ' ht hD₁ hμ.le hload hQ₀ hQ' hp₀ hs hs'
        ht₀ hN hμ' hu' hdr' h₁ h₂ ht₁ hshort
    refine ⟨f,hf,h₃,?_⟩
    rw [hwt,hnext]
    exact h₄

end CausalEraseGatesRaiseLinearAttentionRecall
