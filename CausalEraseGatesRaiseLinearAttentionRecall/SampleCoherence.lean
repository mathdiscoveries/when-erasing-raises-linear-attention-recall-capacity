/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.MainSpecialized

/-!
# Coherence tests on all pairs in the sample
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
variable {r d m : ℕ} [NeZero r] [NeZero d] {L u s : ℝ}

/-- The directional part of Ω₀, including pairs in future batches. -/
theorem sample_coherence (hm : 0 < m) (hm' : log m ≤ L)
    (hL : 1 ≤ L) (hs : 10000*L ≤ s) (hs' : log s ≤ u) :
    let A := √(s/d)
    let R := √(s/r)
    (sampleLaw r d m).real {x | ¬ ∀ i j, i ≠ j →
      |⟪(x i).1.val,(x j).1.val⟫_ℝ| ≤ A ∧
      |⟪(x i).2.val,(x j).2.val⟫_ℝ| ≤ R} ≤ exp (-50*L) := by
  let _ := sampleLaw_probability r d m
  let _ := spherical_probability r
  let _ := spherical_probability d
  have dpos := NeZero.pos d
  have rpos := NeZero.pos r
  have hs₀ : 0 < s := by linarith
  have hk := projection_budget (d := (d:ℝ)) (by positivity) hs₀ hs' hL hs
  have hv := projection_budget (d := (r:ℝ)) (by positivity) hs₀ hs' hL hs
  intro A R
  let p := 2 * exp (-(d:ℝ)*A^2/2)
  let q := 2 * exp (-(r:ℝ)*R^2/2)
  have hp : 0 < p := by unfold p; positivity
  have hq : 0 < q := by unfold q; positivity
  have hp' : log p ≤ -4000*L := hk.2.2.2
  have hq' : log q ≤ -4000*L := hv.2.2.2
  have h₀ : (m:ℝ)*(m*(p+q)) ≤ exp (-50*L) := by
    have h : log (p+q) ≤ -100*L := log_pair_budget hp hq (by linarith) (by linarith)
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_exp]
    linarith
  let P := fun (x : Sample r d m) (i j : Fin m) => i ≠ j →
    |⟪(x i).1.val,(x j).1.val⟫_ℝ| ≤ A ∧ |⟪(x i).2.val,(x j).2.val⟫_ℝ| ≤ R
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((all_pairs _ Finset.univ P (by positivity) ?_).trans h₀)
  · exact fun x hx h => hx fun i j => h i (Finset.mem_univ i) j (Finset.mem_univ j)
  intro i _ j _
  unfold P
  by_cases hij : i = j
  · simp [hij]; positivity
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add
    (pair_cap Prod.fst measurePreserving_fst hij hk.1.le)
    (pair_cap Prod.snd measurePreserving_snd hij hv.1.le)))
  intro x hx
  by_contra hn
  exact hx fun _ => ⟨(lt_of_not_ge fun h => hn (Or.inl h)).le,
    (lt_of_not_ge fun h => hn (Or.inr h)).le⟩
end CausalEraseGatesRaiseLinearAttentionRecall
