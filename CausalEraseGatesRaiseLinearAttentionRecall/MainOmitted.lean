/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.FiniteMainLists

/-!
# Restoration of the two omitted blocks in each main score
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
variable {m r d B D : ℕ} [NeZero r] [NeZero d]

set_option maxHeartbeats 800000 in
/-- Equation (3.6), with the diagonal signal restored separately. -/
theorem main_omitted (main : Finset (Fin m)) (block : Fin m → Fin B)
    (hblock : ∀ A : Finset (Fin B),
      (main \ (main.filter fun k => block k ∉ A)).card ≤ A.card * (m / B + 1))
    (hD : 1 ≤ D) {A L R a s E N : ℝ}
    (hA : 0 < A) (h : 40*L ≤ (d:ℝ)*A^2) (hm : (m:ℝ) ≤ (r:ℝ)*d)
    (ha : 0 < a) (hv : (m:ℝ)*8 ≤ (a/4)^2) (hs : 0 ≤ s) (ht : a*s ≤ m)
    (hn : (((D+1)*(m/B+1) : ℕ):ℝ) ≤ N) (hR : 0 ≤ R)
    (hE : A + R + A * √(s * (N + a*s) / r) ≤ E) :
    let p := ((m:ℝ)+1) * ((exp (1-s) + m * (2 * (√2 * exp (-(a/16))))) * exp (5/16))
    let z := (m:ℝ) * (m * ((2 * exp (-(d:ℝ)*A^2/2) + 2 * exp (-(r:ℝ)*R^2/2)) +
      (p + (2 * (√2 * exp (-s/4)) + 2 * exp (-(20*L))))))
    let keep := fun X : Finset (Fin B) => main.filter fun k => block k ∉ X
    let S := fun (x : Sample r d m) (i j : Fin m) =>
      (x j).2.val ⬝ᵥ (writesOn (keep {block i,block j}) x *ᵥ (x i).1.val)
    (sampleLaw r d m).real {x | ¬ ∀ i ∈ main, ∀ j ∈ main,
      |(x j).2.val ⬝ᵥ (writesOn main x *ᵥ (x i).1.val) -
        ((if i = j then 1 else 0) + S x i j)| ≤ E} ≤ z := by
  let _ := sampleLaw_probability r d m
  intro p z keep S
  unfold z p
  apply all_pairs _ _ _ (by positivity)
  intro i hi j hj
  let X : Finset (Fin B) := {block i,block j}
  let I := main \ keep X
  have hi' : i ∈ I := by simp [I,keep,X,hi]
  have hj' : j ∈ I := by simp [I,keep,X,hj]
  have hx : X.card ≤ D+1 := by
    have hh := Finset.card_insert_le (block i) ({block j} : Finset (Fin B))
    rw [Finset.card_singleton] at hh
    exact hh.trans (Nat.add_le_add_right hD 1)
  have hc : (I.card:ℝ) ≤ N :=
    le_trans (by exact_mod_cast (hblock X).trans (Nat.mul_le_mul_right _ hx)) hn
  have he (x : Sample r d m) :
      (x j).2.val ⬝ᵥ (writesOn main x *ᵥ (x i).1.val) -
        ((if i = j then 1 else 0) + S x i j) =
      (x j).2.val ⬝ᵥ (writesOn I x *ᵥ (x i).1.val) - (if i = j then 1 else 0) := by
    unfold I
    rw [← writes_diff (show keep X ⊆ main from Finset.filter_subset _ _),sub_mulVec,
      dotProduct_sub,add_comm,← sub_sub]
  by_cases hij : i = j
  · subst j
    refine (measureReal_mono ?_).trans ((omitted_diagonal hi' hA h hm ha hv hs ht hc).trans
      (le_add_of_nonneg_left (by positivity)))
    intro x hx hh
    apply hx
    rw [he,ite_eq_left rfl]
    exact hh.2.2.trans (le_trans (le_add_of_nonneg_left (add_nonneg hA.le hR)) hE)
  refine (measureReal_mono ?_).trans (omitted_rival hi' hj' hij hA h hm ha hv hs ht hc hR)
  intro x hx
  apply lt_of_le_of_lt hE
  apply lt_of_not_ge
  intro hh
  apply hx
  rw [he,ite_eq_right hij,sub_zero]
  exact hh
end CausalEraseGatesRaiseLinearAttentionRecall
