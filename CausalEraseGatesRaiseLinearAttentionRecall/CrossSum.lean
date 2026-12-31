/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.RetainedSum
public import CausalEraseGatesRaiseLinearAttentionRecall.VectorConcentration

/-!
# Stopped cross terms in the main phase
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
variable {r d m : ℕ}

/-- Sum of the cross terms with a cutoff on the preceding matrix at each step. -/
@[expose] noncomputable def crossSum (I : Finset (Fin m)) (t : ℕ) (x : Sample r d m) :=
  ∑ i ∈ I.filter (fun j => j.val < t),
    2 * ((x i).2.val ⬝ᵥ (cutSum I i.val x *ᵥ (x i).1.val))

theorem crossSum_step (I : Finset (Fin m)) (x : Sample r d m) (i : Fin m)
    (z : Direction d × Direction r) :
    crossSum I (i.val+1) (Function.update x i z) = crossSum I i.val x +
      2 * (z.2.val ⬝ᵥ ((if i ∈ I then cutSum I i.val x else 0) *ᵥ z.1.val)) := by
  let Y (j : Fin m) (y : Sample r d m) :=
    2 * ((y j).2.val ⬝ᵥ (cutSum I j.val y *ᵥ (y j).1.val))
  have hy : ∀ j x y, (∀ k : Fin m, k.val ≤ j.val → x k = y k) → Y j x = Y j y := by
    intro j x y h
    simp only [Y,h j le_rfl,cutSum_prefix I j.val x y (fun k hk => h k hk.le)]
  have he := cutSum_prefix I i.val (Function.update x i z) x
    (fun k hk => Function.update_of_ne (Fin.ne_of_val_ne hk.ne) _ _)
  unfold crossSum
  rw [refresh_prefix I Y hy]
  split <;> simp [Y,he]

theorem crossSum_measurable (I : Finset (Fin m)) (t : ℕ) :
    Measurable (crossSum (r := r) (d := d) I t) := by
  have h (i : Fin m) := cutSum_measurable (r := r) (d := d) I i.val
  unfold crossSum
  simp only [dotProduct,mulVec]
  fun_prop
end CausalEraseGatesRaiseLinearAttentionRecall
