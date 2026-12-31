/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.ImageMotion
public import CausalEraseGatesRaiseLinearAttentionRecall.MainSpecialized

/-!
# Simultaneous readouts of the unit-write memory
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {m r d : ℕ} [NeZero r] [NeZero d] {A L a s u W : ℝ}

set_option maxHeartbeats 900000 in
/-- Main phase of Proposition 3.4(b,c), before choosing scales. Each
test omits at most two writes, independent of the block partition. -/
theorem main_readouts (I : Finset (Fin m))
    (hA : 0 < A) (h : 40*L ≤ (d:ℝ)*A^2) (hm : (m:ℝ) ≤ (r:ℝ)*d)
    (ha : 0 < a) (hv : (m:ℝ)*8 ≤ (a/4)^2) (hs : 0 ≤ s) (ht : a*s ≤ m)
    (hu : 128 ≤ u) (hr : (m:ℝ) / r ≤ u^2/48) (hd : (m:ℝ) / d ≤ u^2/48)
    (hw : (m:ℝ) + a*s + s * (u*s * √((m:ℝ) + a*s)) ≤ W) :
    let p := ((m:ℝ)+1) * ((exp (1-s) + m * (2 * (√2 * exp (-(a/16))))) * exp (5/16))
    let q := 4 * (r + d : ℝ) * exp (-s) + p + m * (8 * exp (-s/4))
    let M := fun (x : Sample r d m) i => (writesOn I x).toEuclideanLin (x i).1.val
    let V := fun (x : Sample r d m) i => ((writesOn I x)ᵀ).toEuclideanLin (x i).2.val
    (sampleLaw r d m).real {x | ¬ ∀ i ∈ I, ∀ j ∈ I,
      ‖M x i‖ ≤ √(W/d)+2 ∧ ‖V x i‖ ≤ √(W/r)+2 ∧
      (i ≠ j → |⟪M x i,M x j⟫_ℝ| ≤
        A*(u*s*√(W/d)) + (2*(√(W/d)+2)+√(W/d)*2))} ≤
      (m:ℝ) * (m * (q + (4*(r + d : ℝ)*exp (-s) + 2*exp (-(20*L))))) := by
  let _ := sampleLaw_probability r d m
  intro p q M V
  have hq : 0 ≤ q := by unfold q p; positivity
  apply all_pairs _ _ _ (by positivity)
  intro i _ j _
  let J := (I.erase i).erase j
  have hi : i ∉ J := by simp [J]
  have hj : j ∉ J := by simp [J]
  have hJ : (J.card:ℝ) ≤ m := by exact_mod_cast (Finset.card_le_univ J).trans (by simp)
  have h₁ := energy_all J hm ha hv hs ht hu hr hd hw
  have h₂ := main_operator J hu
    ((div_le_div_of_nonneg_right hJ (by positivity)).trans hr)
    ((div_le_div_of_nonneg_right hJ (by positivity)).trans hd) s
  have h₃ : (sampleLaw r d m).real {x | ¬ (i ≠ j →
      let B := writesOn J x
      |(B *ᵥ (x i).1.val) ⬝ᵥ (B *ᵥ (x j).1.val)| ≤
        A * (‖B‖ * √(∑ b, (B *ᵥ (x i).1.val) b ^ 2)))} ≤ 2*exp (-(20*L)) := by
    by_cases hne : i = j
    · simp [hne]; positivity
    refine (measureReal_mono ?_).trans (fresh_overlap i j hne (writesOn J)
      (writes_continuous J) (writes_fixed hj) hA h)
    exact fun _ hx => lt_of_not_ge fun e => hx fun _ => e
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add h₁
    ((measureReal_union_le _ _).trans (add_le_add h₂ h₃))))
  intro x hx
  simp only [Set.mem_union,Set.mem_ofPred_eq]
  by_contra! hn
  have hb := restored_images (writesOn I x) (writesOn J x) (x i).1 (x j).1 (x i).2
    (two_deletions I i j x) hn.2.1.le hA.le (hn.1 i hi).1 (hn.1 j hj).1 (hn.1 i hi).2
  exact hx ⟨hb.1,hb.2.1,fun e => hb.2.2 (hn.2.2 e)⟩
end CausalEraseGatesRaiseLinearAttentionRecall
