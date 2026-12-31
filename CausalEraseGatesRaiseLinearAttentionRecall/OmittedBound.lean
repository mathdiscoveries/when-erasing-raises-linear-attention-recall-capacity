/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.OmittedReadouts

/-!
# Deterministic readout thresholds for small sets of omitted writes
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
variable {r d m : ℕ} [NeZero r] [NeZero d] {A L a s : ℝ}

theorem omitted_bound {I : Finset (Fin m)} {i j : Fin m} (hi : i ∉ I) (hj : j ∉ I)
    (hA : 0 < A) (h : 40*L ≤ (d:ℝ)*A^2) (hm : (m:ℝ) ≤ (r:ℝ)*d)
    (ha : 0 < a) (hv : (m:ℝ)*8 ≤ (a/4)^2) (hs : 0 ≤ s) (ht : a*s ≤ m)
    {N : ℝ} (hn : (I.card:ℝ) ≤ N) :
    (sampleLaw r d m).real {x |
      let B := writesOn I x
      let V := s * (N + a*s)
      ¬ ((∑ b, (B *ᵥ (x i).1.val) b ^ 2) ≤ V / d ∧
        (∑ b, (Bᵀ *ᵥ (x j).2.val) b ^ 2) ≤ V / r ∧
        |(x j).2.val ⬝ᵥ (B *ᵥ (x i).1.val)| ≤ A * √(V / r))} ≤
      ((m:ℝ)+1) * ((exp (1-s) + m * (2 * (√2 * exp (-(a/16))))) * exp (5/16)) +
      (2 * (√2 * exp (-s/4)) + 2 * exp (-(20*L))) := by
  let _ := sampleLaw_probability r d m
  have hr : 0 < (r:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  have hd : 0 < (d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add
    (main_frobenius I hm ha hv ht) (omitted_readouts hi hj hA h s)))
  intro x hx
  simp only [Set.mem_union,Set.mem_ofPred_eq]
  by_contra! e
  obtain ⟨he,hk,hv',hz⟩ := e
  let B := writesOn I x
  have hb : s * (Bᵀ*B).trace ≤ s * (N+a*s) := by
    apply mul_le_mul_of_nonneg_left _ hs
    change |(Bᵀ*B).trace - (I.card:ℝ)| < a*s at he
    linarith [(abs_lt.mp he).2]
  have hk' := (le_div_iff₀' hd).mpr (hk.trans hb)
  have hv'' := (le_div_iff₀' hr).mpr (hv'.trans hb)
  exact hx ⟨hk',hv'',hz.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv'') hA.le)⟩
end CausalEraseGatesRaiseLinearAttentionRecall
