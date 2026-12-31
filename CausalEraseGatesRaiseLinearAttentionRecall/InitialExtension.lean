/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.WriteExtension

/-!
# First repair batch with the main correction as a conditional test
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


include hg hpl in
set_option maxHeartbeats 1000000 in
theorem initial_extension (hl : l.Nodup)
    {b : ℕ} (block : Fin m → Fin b) (D : ℕ) (δ : ℝ)
    (hu : 1 ≤ u) (hd : 10000000*u ≤ log d) (hr : 10000000*u ≤ log r)
    (he : L = log r+log d) (hm : 0 < m) (hm' : log m ≤ L)
    (hs : 10000*L ≤ s) (hs' : log s ≤ u)
    (ht : 0 < l.toFinset.card) (ht' : log l.toFinset.card ≤ L-62500*u)
    (ht₀ : L-125001*u ≤ log l.toFinset.card) :
    let I := p.toFinset
    let G := fun (x : X) => repairCut (exp (L/2-250000*u))
      (initialCorrection I block ((1+δ/100)*m/d) (1-10*(δ/100)) (δ/100) D x)
    ∃ f : Schedule r d m, Admissible erase f ∧ (∀ i ∈ p, f i = g i) ∧
      (sampleLaw r d m).real {x | ¬ ExtensionTests I I T S (Next f) (Weights f) L u δ s (InitialTests I G u) x} ≤
        exp (-500*u) := by
  intro I G
  let Γ := exp (L/2-250000*u)
  have hΓ : log Γ = L/2-250000*u := log_exp _
  have dpos := NeZero.pos d
  have rpos := NeZero.pos r
  have ha : log (√((r:ℝ)*d)*Γ/l.toFinset.card) ≤ -124999*u := by
    unfold Γ
    rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_sqrt (by positivity),log_mul (by positivity) (by positivity),log_exp]
    linarith
  obtain ⟨f,hf,hp,hb⟩ := write_extension hg hpl hl
    (initialCorrection I block ((1+δ/100)*m/d) (1-10*(δ/100)) (δ/100) D)
    (initial_measurable _ _ _ _ _) (initial_history hpl _ _ _ _)
    hu hd hr he hm hm' hs hs' ht ht' (by linarith) (exp_pos _) hΓ.le (.inl ha)
  refine ⟨f,hf,hp,?_⟩
  let _ := sampleLaw_probability r d m
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (hb.trans (exp_le_exp.mpr (by linarith)))
  intro x hx h
  apply hx
  refine ⟨h.1,?_⟩
  intro n w ρ hj hc _ hstage _ _ _ hρ hz hfirst
  exact h.2 n δ I I w ρ hj (fun i j hij => (hc i j hij).1) hstage hρ hz
    hfirst.1 hfirst.2.1 ⟨fun j _ => hfirst.2.1 j,hfirst.2.2⟩

end CausalEraseGatesRaiseLinearAttentionRecall
