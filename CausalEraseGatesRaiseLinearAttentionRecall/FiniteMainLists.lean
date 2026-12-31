/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.BlockIntervals

/-!
# Finite main phase bounds for a deterministic interval partition
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
variable {m r d B D : ℕ}

/-- A single finite bound for both orientations, all retained scores and the key
energy check in the definition of every initial danger list. The envelope Z
can use a different cap exponent from the deletion errors. -/
theorem finite_main_lists [NeZero r] [NeZero d] (main : Finset (Fin m))
    (hb : 0 < B) (hD : 1 ≤ D) {A L R a s u W E N t b τ T F Z : ℝ}
    (hA : 0 < A) (h : 40*L ≤ (d:ℝ)*A^2) (hm : (m:ℝ) ≤ (r:ℝ)*d)
    (ha : 0 < a) (hv : (m:ℝ)*8 ≤ (a/4)^2) (hs : 0 ≤ s) (ht : a*s ≤ m)
    (hn : (((D+1)*(m/B+1) : ℕ):ℝ) ≤ N) (hR : 0 ≤ R)
    (hE : A + R + A * √(s * (N + a*s) / r) ≤ E)
    (hu : 128 ≤ u) (hr : (m:ℝ) / r ≤ u^2/48) (hd : (m:ℝ) / d ≤ u^2/48)
    (hw : (m:ℝ) + a*s + s * (u*s * √((m:ℝ) + a*s)) ≤ W)
    (hpos : 0 < t) (hexp : 0 ≤ b)
    (hcap : 2*W*b ≤ (r:ℝ)*d*t^2) (hτ : t + 2*E ≤ τ)
    (hT : 0 < T) (hF : 40*F ≤ (d:ℝ)*T^2) (hZ : T*√(W/r) ≤ Z) :
    ∃ block : Fin m → Fin B,
    (∀ A : Finset (Fin B),
      (main \ (main.filter fun k => block k ∉ A)).card ≤ A.card * (m / B + 1)) ∧
    let p := ((m:ℝ)+1) * ((exp (1-s) + m * (2 * (√2 * exp (-(a/16))))) * exp (5/16))
    let q := 4 * (r + d : ℝ) * exp (-s) + p + m * (8 * exp (-s/4))
    let z := (m:ℝ) * (m * ((2 * exp (-(d:ℝ)*A^2/2) + 2 * exp (-(r:ℝ)*R^2/2)) +
      (p + (2 * (√2 * exp (-s/4)) + 2 * exp (-(20*L))))))
    let keep := fun A : Finset (Fin B) => main.filter fun k => block k ∉ A
    let S := fun (x : Sample r d m) (i j : Fin m) =>
      (x j).2.val ⬝ᵥ (writesOn (keep {block i,block j}) x *ᵥ (x i).1.val)
    (sampleLaw r d m).real {x | ¬ (
      (∀ i ∈ main, ((main.erase i).filter fun j => τ ≤ S x i j).card < D) ∧
      (∀ i ∈ main, ((main.erase i).filter fun j => τ ≤ S x j i).card < D) ∧
      (∀ i ∈ main, ∀ j ∈ main, |S x i j| ≤ Z ∧
        (∑ l, (writesOn (keep {block i,block j}) x *ᵥ (x i).1.val) l ^ 2) ≤ W/d))} ≤
      (((D+1:ℕ):ℝ)+1) * (((B:ℝ)+1)^(D+1) * (q+z)) +
      ((m:ℝ) * ((m:ℝ)^D * (exp (-b)^D + exp (-b)^D)) +
        (m:ℝ) * (m * (2 * exp (-(20*F))))) := by
  obtain ⟨block,hblock⟩ := block_intervals main hb
  refine ⟨block,hblock,?_⟩
  have hc : 2*(W/d)*b ≤ (r:ℝ)*t^2 := by
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by exact_mod_cast (NeZero.pos d) : 0 < (d:ℝ))]
    convert hcap using 1
    ring
  have hh : 2*(W/r)*b ≤ (d:ℝ)*t^2 := by
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by exact_mod_cast (NeZero.pos r) : 0 < (r:ℝ))]
    convert hcap using 1
    ring
  intro p q z
  have hq : 0 ≤ q := by unfold q p; positivity
  have hz : 0 ≤ z := by unfold z p; positivity
  apply main_lists main block hD hpos hexp hc hh hτ hT hF hZ hq hz
    (fun I => energy_all I hm ha hv hs ht hu hr hd hw)
  intro X hx
  refine omitted_pairs _ hA h hm ha hv hs ht ?_ hR hE
  exact le_trans (by exact_mod_cast (hblock X).trans (Nat.mul_le_mul_right _ hx)) hn
end CausalEraseGatesRaiseLinearAttentionRecall
