/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.OmittedDiagonal
public import CausalEraseGatesRaiseLinearAttentionRecall.PairTail
public import CausalEraseGatesRaiseLinearAttentionRecall.Retained

/-!
# Off-diagonal contribution of omitted writes
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
variable {r d m : ℕ} [NeZero r] [NeZero d] {A L a s : ℝ}

/-- The two off-diagonal self contributions are bounded by ordinary cap tails. -/
theorem omitted_rival {I : Finset (Fin m)} {i j : Fin m}
    (hi : i ∈ I) (hj : j ∈ I) (he : i ≠ j)
    (hA : 0 < A) (h : 40*L ≤ (d:ℝ)*A^2) (hm : (m:ℝ) ≤ (r:ℝ)*d)
    (ha : 0 < a) (hv : (m:ℝ)*8 ≤ (a/4)^2) (hs : 0 ≤ s) (ht : a*s ≤ m)
    {N : ℝ} (hn : (I.card:ℝ) ≤ N) {R : ℝ} (hR : 0 ≤ R) :
    (sampleLaw r d m).real {x |
      A + R + A * √(s * (N + a*s) / r) <
        |(x j).2.val ⬝ᵥ (writesOn I x *ᵥ (x i).1.val)|} ≤
      (2 * exp (-(d:ℝ)*A^2/2) + 2 * exp (-(r:ℝ)*R^2/2)) +
      (((m:ℝ)+1) * ((exp (1-s) + m * (2 * (√2 * exp (-(a/16))))) * exp (5/16)) +
      (2 * (√2 * exp (-s/4)) + 2 * exp (-(20*L)))) := by
  let _ := spherical_probability r
  let _ := spherical_probability d
  let _ := sampleLaw_probability r d m
  let J := (I.erase i).erase j
  have hi' : i ∉ J := by simp [J]
  have hj' : j ∉ J := Finset.notMem_erase _ _
  have hn' : (J.card:ℝ) ≤ N := by
    have hc : J.card ≤ I.card := Finset.card_erase_le.trans Finset.card_erase_le
    exact le_trans (by exact_mod_cast hc) hn
  have hk := pair_cap (r := r) (d := d) Prod.fst measurePreserving_fst he.symm hA.le
  have hv' := pair_cap (r := r) (d := d) Prod.snd measurePreserving_snd he.symm hR
  simp only [inner_dot] at hk hv'
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add
    ((measureReal_union_le _ _).trans (add_le_add hk hv'))
    (omitted_bound hi' hj' hA h hm ha hv hs ht hn')))
  intro x hx
  simp only [Set.mem_union,Set.mem_ofPred_eq]
  by_contra! e
  rw [Set.mem_ofPred_eq,writes_off_diagonal hi hj he] at hx
  exact hx.not_ge ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (by linarith [e.1.1,e.1.2])) e.2.2.2))
end CausalEraseGatesRaiseLinearAttentionRecall
