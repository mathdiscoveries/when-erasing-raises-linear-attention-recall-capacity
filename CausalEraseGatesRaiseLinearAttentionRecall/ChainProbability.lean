/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.ChainSuccess
public import CausalEraseGatesRaiseLinearAttentionRecall.MainReady
public import CausalEraseGatesRaiseLinearAttentionRecall.LastScaled

/-!
# Failure budget for all stages of the causal schedule
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
theorem failure_range {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {E : ℕ} {P : ℕ → Ω → Prop} {a : ℝ}
    (h : ∀ n, n < E → μ.real {x | ¬ P n x} ≤ a) :
    μ.real {x | ¬ ∀ n, n < E → P n x} ≤ E*a := by
  simpa only [Finset.mem_range, Finset.card_range] using
    bad_family μ (Finset.range E) (fun x n => P n x) (fun n hn => h n (Finset.mem_range.mp hn))

theorem chain_failure_budget {E : ℕ} {u L : ℝ} (hu : 10 ≤ u)
    (hE : 0 < E) (hL : 10000000*u ≤ L) (hE₁ : (E:ℝ)+1 ≤ exp u) :
    exp (-L/20) + (exp (-1000*u) + (E*exp (-500*u)+E*exp (-L/10))) ≤ exp (-400*u) := by
  have hlog : log E ≤ u := (log_le_iff_le_exp (by positivity)).mpr (by linarith)
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_exp]
  repeat' apply log_pair_budget (by positivity) (by positivity)
  all_goals simp (disch := positivity) only [log_mul,log_exp]; linarith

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
local notation "S" => (fun (g : Schedule r d m) (n : ℕ) (x : X) => advance g (p n) x 0)
local notation "U" => (fun (g : Schedule r d m) (n : ℕ) (x : X) (i : Fin m) =>
  ite (a i = n+1) (Prod.snd (g i (fun j => x (Subtype.val j)))) 0)
local notation "W" => (fun (g : Schedule r d m) (n : ℕ) (x : X) (i : Fin m) =>
  ite (0 < a i ∧ a i ≤ n) (Prod.snd (g i (fun j => x (Subtype.val j)))) 0)


local notation "J" => (fun (n : ℕ) => List.toFinset (l n))
local notation "P" => (fun (n : ℕ) => List.toFinset (p n))

local notation "MainSet" => List.toFinset (p 0)
include hp hj hpl in
set_option maxHeartbeats 1200000 in
theorem chain_probability
    (hu : 10 ≤ u) (hd : 10000000*u ≤ log d) (hr : 10000000*u ≤ log r)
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
    (hratio : ∀ n, n+1 < E → ((J n).card:ℝ) ≤ 2*Q^(δ/24)*(J (n+1)).card)
    (hE₁ : (E:ℝ)+1 ≤ exp u)
    (hslack : ((E:ℝ)+2)*(2*exp (-10*u)) ≤ δ/100)
    (hE : 0 < E) (ha : ∀ i, a i ≤ E) (hf : p E = List.finRange m)
    (hi : ∀ i, i ∈ MainSet ↔ a i = 0)
    (hcount : |((MainSet).card:ℝ)-m| ≤ exp (L-62500*u))
    (hlast : (J (E-1)).card = ⌈μ*Q^(δ/6)⌉₊)
    (hm₂ : (m:ℝ) ≤ (r:ℝ)*d)
    (hb : 0 < b) (hb₁ : 62500*u ≤ log b) (hb₂ : log b ≤ 62501*u)
    (hD₂ : ((D+1:ℕ):ℝ)*δ ≤ 22) (hc : 0 ≤ c) (hc' : c ≤ (δ/100)^2/2) :
    ∃ g : Schedule r d m, Admissible erase g ∧ 1-exp (-400*u) ≤ recallProb g := by
  let _ := sampleLaw_probability r d m
  have hu₀ : 1 ≤ u := by linarith
  have hR : L ≤ L+log μ := le_add_of_nonneg_right (log_nonneg hμ.le)
  have hcu : c*L = 1000000*u := by rw [hQ']; linarith
  obtain ⟨block,hmain⟩ := main_ready MainSet hu₀ hd hr he hm₁ hm' hm₀ hm₂ hs hs'
    hb hb₁ hb₂ hD hD' hδ hδ' ht hD₁ hD₂ hR hload hc hc' hcu
  obtain ⟨g,hg,hstart,hcheck⟩ := assemble_schedule hp hj hpl block
    hu₀ hd hr he hm₁ hm' hm₀ hD hD' hδ hδ' ht hD₁ hμ hload hQ hQ' hs hs' hμ' hu'
    hr₂ hd₂ hμ₀ hn hap hl hz hsize hratio
  have hdis : Disjoint MainSet (J (E-1)) := by
    refine Finset.disjoint_left.mpr ?_
    intro i h₁ h₂
    rw [hi] at h₁
    rw [hj] at h₂
    omega
  have hend := last_scaled MainSet (J (E-1)) (S g (E-1))
    (chain_measurable g hg (E-1)) (chain_fixed hpl g (E-1)) hdis
    hu₀ hd hr he hm₁ hm' hm₀ hD hD' hδ hδ' ht hD₁ hμ hload hQ hQ' hlast
  have hbatch := failure_range hcheck
  have hfresh := bad_family (sampleLaw r d m) (Finset.range E)
    (fun x n => F (S g n x) + s*(‖S g n x‖*√(F (S g n x))) ≤ (1+δ/200)*m →
      (∀ i ∈ J n, ‖A (S g n x) x i‖^2 ≤ (1+δ/200)*m/d ∧
        ‖B (S g n x) x i‖^2 ≤ (1+δ/200)*m/r) ∧
      ∀ i j,
        (i ∈ J n → (j ∈ J n ∨ ‖B (S g n x) x j‖^2 ≤ (1+δ/100)*m/r) → |Y (S g n x) x i j| ≤ 1.5) ∧
        (i ∉ J n → j ∈ J n → ‖A (S g n x) x i-W g n x i • V x i‖^2 ≤ (1+δ/100)*m/d →
          |Y (S g n x) x i j| ≤ 1.5 + |W g n x i| * |⟪V x j,V x i⟫_ℝ|))
    (fun n _ => chain_fresh hp hpl g hg n hu₀ hd hr he hm₁ hm' hδ hμ.le hload hs)
  have hall := failure_pair hmain (failure_pair hend (failure_pair hbatch hfresh))
  have hfail : (sampleLaw r d m).real {x | ¬ Perfect g x} ≤ exp (-400*u) := by
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (hall.trans ?_)
    · intro x hx h
      apply hx
      exact chain_success (D := D) hp hj block g x hu hd hr he hm₁ hm' hm₀
        (by linarith) hs' hδ ht hE₁ hslack hE ha hf hi hcount (hstart x)
        h.2.2.1
        (fun n hn => h.2.2.2 n (Finset.mem_range.mpr hn)) h.2.1 h.1
    rw [Finset.card_range]
    exact chain_failure_budget hu hE (by linarith) hE₁
  refine ⟨g,hg,sub_le_iff_le_add.mpr ?_⟩
  unfold recallProb
  have h := measureReal_union_le (μ := sampleLaw r d m) {x | Perfect g x} {x | ¬ Perfect g x}
  rw [show {x | Perfect g x} ∪ {x | ¬ Perfect g x} = Set.univ by
    ext x; simp [Classical.em],probReal_univ] at h
  exact h.trans (add_le_add le_rfl hfail)

end CausalEraseGatesRaiseLinearAttentionRecall
