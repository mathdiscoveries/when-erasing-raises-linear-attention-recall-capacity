/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.EraseExtension
public import CausalEraseGatesRaiseLinearAttentionRecall.FlagReady
public import CausalEraseGatesRaiseLinearAttentionRecall.EraseLog

/-!
# Short repair batches with the previous prefix and projected-value tests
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

variable {g : Schedule r d m} {p l a : List (Fin m)}
    (hg : Admissible true g) (hpl : ∀ i ∈ l, ∀ j ∈ p, j < i)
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
theorem later_erase_extension (hl : l.Nodup)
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
    (hdr : log d ≤ log r) (h₁ : d ≤ μ^2) (h₂ : (r:ℝ)/d ≤ μ^2)
    (ht₂ : log μ+30000000*u ≤ log l.toFinset.card) (ht₄ : (l.toFinset.card:ℝ) < r/μ) :
    ∃ f : Schedule r d m, Admissible true f ∧ (∀ i ∈ p, f i = g i) ∧
      (sampleLaw r d m).real {x | ¬ ExtensionTests I p.toFinset T S (Next f) (Weights f)
        L u δ s (LaterTests I J O S L u δ s) x} ≤ exp (-500*u) := by
  let C := (1+δ/100)*m/d
  let τ := 1-10*(δ/100)
  let N := (J.card:ℝ)*Q^(-δ/2)/μ
  have dpos := NeZero.pos d
  have rpos := NeZero.pos r
  have hμ₀ : 0 < μ := by linarith
  have hN₀ : 0 < N := by unfold N; positivity
  have hO : Measurable O := advance_measurable g a hg _ measurable_const
  let _ := sampleLaw_probability r d m
  let η := √(Q^(c/100)*(1+N)/d)
  let β := s^2*d*(η/l.toFinset.card)
  have hd₀ : 0 < (d:ℝ) := by positivity
  have hη' : log η = (10000*u+log (1+N)-log d)/2 := by
    unfold η
    rw [log_sqrt (by positivity),log_div (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_rpow hQ]
    linarith
  have htp : 0 < (l.toFinset.card:ℝ) := by positivity
  obtain ⟨h₃,h₄,h₅⟩ := short_batch_budget hd₀ (by positivity : 0 < (r:ℝ)) hμ₀
    htp hμ' h₁ h₂ ht₄
  obtain ⟨hN',hη,hη₁,hη₂,hβ,hβ₁,hβ₂,hβ₃,hβ₄⟩ := erase_cutoff_budget hQ hd₀ htp
    (by linarith : 0 < s) hs' hu' hu h₃ h₄ ht₂ hN₀ hN (rfl : η = _) (rfl : β = _)
  obtain ⟨f,hf,hp,hb⟩ := erase_extension hg hpl hl ha hI hJ C τ D
    hu hd hdr he hm₁ hm' hs hs' ht₁ h₅ hη hη₁ hη₂ rfl hβ hβ₂ hβ₁ hβ₃ hβ₄
  have hc := flag_ready I O S hO hfix hdis
    hu hd hr he hm₁ hm' hm₀ hD hD' hδ hδ' ht hD₁ hμ hload hQ hQ' hJ₀ hs hs' hdr hN' hη hη'
  refine ⟨f,hf,hp,?_⟩
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((failure_pair hb hc).trans ?_)
  · intro x hx h
    apply hx
    refine ⟨h.1.1,?_⟩
    intro n w ρ hj hk hkeys hstage htest hnew hsco hρ hz hpre
    obtain ⟨⟨P,v,h₀⟩,hgood,heq⟩ := hpre
    obtain ⟨hcol,hsc⟩ := h.2 P _ v w hI hJ hk h₀ htest hgood
    refine h.1.2 n δ I _ w ρ hj hδ (fun i j h => (hk i j h).2) hstage htest
      hnew hsco hρ hz hcol ?_
    rw [heq]
    exact hsc
  · apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_exp]
    apply log_pair_budget (by positivity) (by positivity)
    all_goals rw [log_exp]; linarith

end CausalEraseGatesRaiseLinearAttentionRecall
