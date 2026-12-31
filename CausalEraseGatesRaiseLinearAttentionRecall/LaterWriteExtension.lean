/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.WriteExtension
public import CausalEraseGatesRaiseLinearAttentionRecall.LaterScaled

/-!
# Long repair batches with the previous prefix tests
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

variable {erase : Bool} {g : Schedule r d m} {p l a : List (Fin m)}
    (hg : Admissible erase g) (hpl : ∀ i ∈ l, ∀ j ∈ p, j < i)
local notation "T" => l.toFinset
local notation "S" => (fun x => advance g p x 0)
local notation "Next" => (fun (f : Schedule r d m) x => advance f (p ++ l) x 0)
local notation "Weights" => (fun (f : Schedule r d m) (x : X) i =>
  ite (i ∈ T) (Prod.snd (f i (fun j => x (Subtype.val j)))) 0)


variable {μ Q c : ℝ} {D : ℕ} {I J : Finset (Fin m)}
    (ha : a ⊆ p) (hI : I ⊆ p.toFinset) (hJ : J ⊆ p.toFinset)
    (hdis : Disjoint I J)
    (hfix : ∀ x y : Sample r d m, (∀ i ∉ J, x i = y i) → advance g a x 0 = advance g a y 0)
local notation "O" => (fun x => advance g a x 0)

include hg hpl ha hI hJ hdis hfix in
set_option maxHeartbeats 2000000 in
theorem later_write_extension (hl : l.Nodup)
    (hu : 1 ≤ u) (hd : 10000000*u ≤ log d) (hr : 10000000*u ≤ log r)
    (he : L = log r+log d) (hm₁ : 0 < m) (hm' : log m ≤ L) (hm₀ : L-u ≤ log m)
    (hD : 1 ≤ D) (hD' : log (D+1:ℕ) ≤ u)
    (hδ : δ ∈ Set.Ioc (0:ℝ) (1/2)) (hδ' : 200000000*u ≤ δ*L)
    (ht : exp (-u) ≤ δ/100) (hD₁ : 20 ≤ (D:ℝ)*δ)
    (hμ : 1 ≤ μ) (hload : 2*(m:ℝ)*(L+log μ) ≤ (1-δ)*r*d)
    (hQ : 0 < Q) (hQ' : L = log Q) (hJ₀ : 0 < J.card)
    (hs : 10000*L ≤ s) (hs' : log s ≤ u)
    (ht₁ : 0 < l.toFinset.card)
    (hN : log (1+(J.card:ℝ)*Q^(-δ/2)/μ) ≤ log l.toFinset.card-log μ-29000000*u)
    (hμ' : 5000000*u ≤ log μ) (hu' : u = c*log Q/1000000)
    (ht₂ : log l.toFinset.card ≤ L-62500*u) (ht₃ : 5000000*u ≤ log l.toFinset.card)
    (ht₄ : (r:ℝ)/μ ≤ l.toFinset.card) :
    ∃ f : Schedule r d m, Admissible erase f ∧ (∀ i ∈ p, f i = g i) ∧
      (sampleLaw r d m).real {x | ¬ ExtensionTests I p.toFinset T S (Next f) (Weights f)
        L u δ s (LaterTests I J O S L u δ s) x} ≤ exp (-500*u) := by
  let C := (1+δ/100)*m/d
  let τ := 1-10*(δ/100)
  let N := (J.card:ℝ)*Q^(-δ/2)/μ
  have dpos := NeZero.pos d
  have rpos := NeZero.pos r
  have hμ₀ : 0 < μ := by linarith
  have hN₀ : 0 < N := by unfold N; positivity
  have hL : log Q = log r+log d := hQ'.symm.trans he
  have hO : Measurable O := advance_measurable g a hg _ measurable_const
  let _ := sampleLaw_probability r d m
  let Γ := √(Q^(c/100)*(1+N))
  have hΓ' : log Γ = 5000*u+log (1+N)/2 := by
    unfold Γ
    rw [log_sqrt (by positivity),log_mul (by positivity) (by positivity),log_rpow hQ]
    linarith
  obtain ⟨hΓ,hΓ₂,ha₁,ha₂⟩ := later_write_cutoff
    (by positivity : 0 < (r:ℝ)) hμ₀ (by positivity : 0 < (l.toFinset.card:ℝ))
    hQ hL hμ' hu' hu (by rwa [← hQ']) ht₄ hN₀ hN (rfl : Γ = _)
  have hQ₀ : Q = (r:ℝ)*d := log_injOn_pos (by exact hQ) (by exact show 0 < (r:ℝ)*d by positivity)
    (by rw [log_mul (by positivity) (by positivity),hL])
  rw [← hQ'] at hΓ₂ ha₂
  rw [hQ₀] at ha₁ ha₂
  obtain ⟨f,hf,hp,hb⟩ := write_extension hg hpl hl
    (fun x => (2:ℝ) • repairBatch J (fun _ => I) C τ O D x)
    ((measurable_const (a := (2:ℝ))).smul (repair_batch_measurable _ _ _ _ _ hO))
    (later_history hpl ha hI hJ C τ)
    hu hd hr he hm₁ hm' hs hs' ht₁ ht₂ ht₃ hΓ hΓ₂ (.inr ⟨ha₁,ha₂⟩)
  have hc := later_scaled I J O hO hfix hdis
    hu hd hr he hm₁ hm' hm₀ hD hD' hδ hδ' ht hD₁ hμ hload hQ hQ' hJ₀ hs hs' hΓ hΓ'
  refine ⟨f,hf,hp,?_⟩
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((failure_pair hb hc).trans ?_)
  · intro x hx h
    apply hx
    refine ⟨h.1.1,?_⟩
    intro n w ρ hj hk hkeys hstage htest hnew hsco hρ hz hpre
    obtain ⟨⟨P,v,h₀⟩,hgood,heq⟩ := hpre
    obtain ⟨hop,hrow,hcol,hsc⟩ := h.2 h₀.main h₀.overlap hk hkeys
    refine h.1.2 n δ I _ w ρ hj (fun i j h => (hk i j h).1) hstage hρ hz hop hrow
      ⟨fun i _ => hrow i,fun i _ => hcol i,?_⟩
    intro i _ j _
    rw [heq]
    exact hsc i j
  · apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_exp]
    apply log_pair_budget (by positivity) (by positivity)
    all_goals rw [log_exp]; linarith

end CausalEraseGatesRaiseLinearAttentionRecall
