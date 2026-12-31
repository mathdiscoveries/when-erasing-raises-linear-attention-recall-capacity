/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.LaterCount

/-!
# Unrepaired rivals in the last epoch
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d m : ℕ} [NeZero r] [NeZero d]
    (I J : Finset (Fin m)) (S : Sample r d m → Matrix (Fin r) (Fin d) ℝ)
    (hm : Measurable S)
    (hf : ∀ x y, (∀ i, i ∉ J → x i = y i) → S x = S y)
    (hd : Disjoint I J) {C τ g : ℝ}
local notation "W" => (fun (x : Sample r d m) i => Matrix.toEuclideanLin (S x)
  (Subtype.val (Prod.fst (x i))))
local notation "V" => (fun (x : Sample r d m) j => Subtype.val (Prod.snd (x j)))

include hm hf hd in
/-- For the last epoch the lists are only a counting device. Use the
whole main set as the length bound so that no rival is discarded. -/
theorem last_rivals (ht : 0 < τ) (hg : 0 ≤ g) (hc : 2*C*g ≤ r*τ^2) :
    (sampleLaw r d m).real {x | ¬ ((∀ i ∈ I, ‖W x i‖^2 ≤ C) →
      ∀ i ∈ I, ∀ j ∈ J, ⟪W x i,V x j⟫_ℝ < τ)} ≤ (J.card:ℝ)*(I.card*exp (-g)) := by
  let _ := sampleLaw_probability r d m
  have h := later_cutoff I J S hm hf hd (D := I.card) ht hg hc (B := 1) one_pos
  rw [div_one] at h
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans h
  intro x hx
  by_contra hn
  apply hx
  intro he i hi j hj
  by_contra! hr
  apply hn
  let L := fun j => dangerList I.card I (W x) C τ (x j).2
  have hmem : i ∈ L j := by
    rw [show L j = _ from danger_complete (w := W x) (v := (x j).2) (τ := τ)
      (Finset.card_filter_le _ _) he]
    exact Finset.mem_filter.mpr ⟨hi,hr⟩
  have h1 : (1:ℝ) ≤ (L j).card := by
    exact_mod_cast Finset.card_pos.mpr (show (L j).Nonempty from ⟨i,hmem⟩)
  exact h1.trans (Finset.single_le_sum (f := fun t => ((L t).card:ℝ))
    (fun _ _ => by positivity) hj)
end CausalEraseGatesRaiseLinearAttentionRecall
