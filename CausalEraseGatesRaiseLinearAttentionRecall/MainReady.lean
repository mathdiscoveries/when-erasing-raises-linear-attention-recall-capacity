/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.InitialScaled

/-!
# Initial data for the epoch induction
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d m B D : ℕ} (main : Finset (Fin m))
variable [NeZero r] [NeZero d] {L u s δ R₀ c : ℝ}
local notation "K" => (fun (x : Sample r d m) i => Subtype.val (Prod.fst (x i)))
local notation "V" => (fun (x : Sample r d m) i => Subtype.val (Prod.snd (x i)))

set_option maxHeartbeats 1000000 in
/-- The main memory and the first correction are tested on the same
sample. No conditioning on a favorable main-phase event is needed. -/
theorem main_ready
    (hu : 1 ≤ u) (hd : 10000000*u ≤ log d) (hr : 10000000*u ≤ log r)
    (he : L = log r+log d) (hm : 0 < m) (hm' : log m ≤ L) (hm₀ : L-u ≤ log m)
    (hm₁ : (m:ℝ) ≤ (r:ℝ)*d) (hs : 10000*L ≤ s) (hs' : log s ≤ u)
    (hb : 0 < B) (hb₁ : 62500*u ≤ log B) (hb₂ : log B ≤ 62501*u)
    (hD : 1 ≤ D) (hD' : log (D+1:ℕ) ≤ u)
    (hδ : δ ∈ Set.Ioc (0:ℝ) (1/2)) (hδ' : 200000000*u ≤ δ*L)
    (ht : exp (-u) ≤ δ/100) (hD₁ : 20 ≤ (D:ℝ)*δ) (hD₂ : ((D+1:ℕ):ℝ)*δ ≤ 22)
    (hR : L ≤ R₀) (hload : 2*(m:ℝ)*R₀ ≤ (1-δ)*r*d)
    (hc : 0 ≤ c) (hc' : c ≤ (δ/100)^2/2) (hcu : c*L = 1000000*u) :
    ∃ block : Fin m → Fin B,
    let τ := 1-10*(δ/100)
    let C := (1+δ/100)*m/d
    let keep := fun A : Finset (Fin B) => main.filter fun k => block k ∉ A
    let S := fun (x : Sample r d m) (i j : Fin m) =>
      (x j).2.val ⬝ᵥ (writesOn (keep {block i,block j}) x *ᵥ (x i).1.val)
    let G := fun (x : Sample r d m) =>
      repairCut (exp (L/2-250000*u)) (initialCorrection main block C τ (δ/100) D x)
    let M := fun (x : Sample r d m) => writesOn main x
    let A := √(s/d)
    let R := √(s/r)
    (sampleLaw r d m).real {x | ¬ (
      (∀ i j, i ≠ j →
        |⟪(x i).1.val,(x j).1.val⟫_ℝ| ≤ A ∧ |⟪(x i).2.val,(x j).2.val⟫_ℝ| ≤ R) ∧
      ‖∑ j ∈ main, vecMulVec (x j).1.val (x j).1.val‖ ≤ exp (log r+10*u) ∧
      ‖M x‖ ≤ exp (max (log d) (log r)/2+6*u) ∧
      |((M x)ᵀ*M x).trace - (main.card:ℝ)| ≤ exp (L-2000000*u) ∧
      (∀ i ∈ main,
        ‖(M x).toEuclideanLin (x i).1.val‖ ≤ √((m:ℝ)/d)+exp (log r/2-1000*u) ∧
        ‖((M x)ᵀ).toEuclideanLin (x i).2.val‖ ≤ √((m:ℝ)/r)+exp (log d/2-1000*u) ∧
        ∀ j ∈ main, i ≠ j →
          |⟪(M x).toEuclideanLin (x i).1.val,(M x).toEuclideanLin (x j).1.val⟫_ℝ| ≤
            exp (log r-1000*u)) ∧
      (∀ i ∈ main, ∀ j ∈ main, |S x i j| ≤ 1.5 ∧
        |(x j).2.val ⬝ᵥ (M x *ᵥ (x i).1.val) -
          ((if i = j then 1 else 0) + S x i j)| ≤ exp (-20000*u)) ∧
      ‖G x‖ ≤ exp (max (log d) (log r)/2-100000*u) ∧
      (∀ l, ‖((G x)ᵀ).toEuclideanLin (V x l)‖ ≤ exp (log d/2-100000*u)) ∧
      (∀ p ∈ main, ‖(G x).toEuclideanLin (K x p)‖ ≤ exp (log r/2-100000*u)) ∧
      (∀ p ∈ main, ∀ l ∈ main,
        |⟪V x l,(G x).toEuclideanLin (K x p)⟫_ℝ -
          ((if p ≠ l ∧ τ ≤ S x p l then 2 else 0) -
            (if p = l ∧ S x p l ≤ -(δ/100) then 2 else 0))| ≤ exp (-100000*u)))} ≤ exp (-L/20) := by
  let _ := sampleLaw_probability r d m
  obtain ⟨block,_,hl⟩ := main_specialized main hu hd hr he hm hm' hm₀ hm₁ hs hs'
    hb hb₁ hb₂ hD hD' hδ hδ' ht hD₁ hD₂ hR hload
  have hmst := main_statistics main hu hd hr he hm hm' hm₀ hm₁ hs hs'
  have hi := initial_scaled main block hu hd hr he hm hm' hs hs' hb hb₂ hD hD' hδ hδ'
    hD₁ hR hload hc hc' hcu
  refine ⟨block,?_⟩
  intro τ C keep S G M A R
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((failure_pair hmst (failure_pair hl hi)).trans ?_)
  · intro x hx hh
    obtain ⟨⟨hk,hk',ho,hf,hj⟩,⟨h₁,h₂,h₃,h₄⟩,h₅⟩ := hh
    exact hx ⟨hk,hk',ho,hf,hj,fun i hi' j hj' => ⟨(h₃ i hi' j hj').1,h₄ i hi' j hj'⟩,
      h₅ h₁ h₂ (fun i hi' j hj' => (h₃ i hi' j hj').2) hk' hk⟩
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_exp]
  repeat' apply log_pair_budget (by positivity) (by positivity)
  all_goals simp (disch := positivity) only [log_mul,log_exp]
  all_goals linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
end CausalEraseGatesRaiseLinearAttentionRecall
