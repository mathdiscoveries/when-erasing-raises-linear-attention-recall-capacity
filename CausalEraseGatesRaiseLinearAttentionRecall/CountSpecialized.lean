/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.LaterCount

/-!
# Excluding large flag counts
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
    (hd : Disjoint I J)
    {C E τ g : ℝ}
local notation "W" => (fun (x : Sample r d m) i => Matrix.toEuclideanLin (S x)
  (Subtype.val (Prod.fst (x i))))
local notation "V" => (fun (x : Sample r d m) j => Subtype.val (Prod.snd (x j)))

local notation "L" => (fun (x : Sample r d m) j => dangerList D I (W x) C τ (Prod.snd (x j)))
local notation "Z" => (fun (x : Sample r d m) => ∑ j ∈ J, (Finset.card (L x j):ℝ))

include hm hf hd in
/-- Markov loss for the cutoff used in the symmetric correction. -/
theorem count_specialized (ht : 0 < τ) (hg : 0 ≤ g) (hc : 2*C*g ≤ r*τ^2)
    {N u : ℝ} (hn : 0 < N) (hN : (J.card:ℝ)*(I.card*exp (-g)) ≤ N) :
    (sampleLaw r d m).real {x | exp (1000*u)*(1+N) ≤ Z x} ≤ exp (-1000*u) := by
  refine (later_cutoff I J S hm hf hd ht hg hc (by positivity)).trans ?_
  rw [div_le_iff₀ (by positivity),← mul_assoc (exp (-1000*u)),← exp_add,show -1000*u+1000*u = 0 by ring,
    exp_zero,one_mul]
  linarith
end CausalEraseGatesRaiseLinearAttentionRecall
