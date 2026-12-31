/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.MainImages
public import CausalEraseGatesRaiseLinearAttentionRecall.MainFrobenius
public import CausalEraseGatesRaiseLinearAttentionRecall.LateScore

/-!
# Separating the test indices among the deleted writes
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
variable {r d m : ℕ}

/-- Matrix of unit writes on an arbitrary set of sample indices. -/
@[expose] noncomputable def writesOn (I : Finset (Fin m)) (x : Sample r d m) :=
  ∑ i ∈ I, vecMulVec (x i).2.val (x i).1.val

theorem writes_continuous (I : Finset (Fin m)) :
    Continuous (writesOn (r := r) (d := d) I) :=
  continuous_finsetSum _ fun i _ => rank_continuous.comp (continuous_apply i)

theorem writes_fixed {I : Finset (Fin m)} {i : Fin m} (hi : i ∉ I)
    (x y : Sample r d m) (h : ∀ j, j ≠ i → x j = y j) : writesOn I x = writesOn I y := by
  apply Finset.sum_congr rfl
  intro j hj
  rw [h j (by rintro rfl; contradiction)]

theorem writes_diff {I J : Finset (Fin m)} (h : J ⊆ I) (x : Sample r d m) :
    writesOn I x - writesOn J x = writesOn (I \ J) x :=
  (Finset.sum_sdiff_eq_sub h).symm

theorem writes_split {I : Finset (Fin m)} {i : Fin m} (hi : i ∈ I) (x : Sample r d m) :
    writesOn I x = vecMulVec (x i).2.val (x i).1.val + writesOn (I.erase i) x :=
  (Finset.add_sum_erase _ _ hi).symm

theorem writes_entry (I : Finset (Fin m)) (i : Fin r) (j : Fin d) :
    Measurable (fun x : Sample r d m => writesOn I x i j) :=
  (by have h := writes_continuous (r := r) (d := d) I; fun_prop)

theorem writes_self {I : Finset (Fin m)} {i : Fin m} (hi : i ∈ I) (x : Sample r d m) :
    writesOn I x *ᵥ (x i).1.val =
      (x i).2.val.ofLp + writesOn (I.erase i) x *ᵥ (x i).1.val ∧
    (writesOn I x)ᵀ *ᵥ (x i).2.val =
      (x i).1.val.ofLp + (writesOn (I.erase i) x)ᵀ *ᵥ (x i).2.val := by
  rw [writes_split hi]
  simp [transpose_add,transpose_vecMulVec,add_mulVec,vecMulVec_mulVec,unit_dot]

theorem writes_diagonal {I : Finset (Fin m)} {i : Fin m} (hi : i ∈ I) (x : Sample r d m) :
    (x i).2.val ⬝ᵥ (writesOn I x *ᵥ (x i).1.val) =
      1 + (x i).2.val ⬝ᵥ (writesOn (I.erase i) x *ᵥ (x i).1.val) := by
  rw [(writes_self hi x).1,dotProduct_add,unit_dot]

theorem writes_off_diagonal {I : Finset (Fin m)} {i j : Fin m}
    (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j) (x : Sample r d m) :
    (x j).2.val ⬝ᵥ (writesOn I x *ᵥ (x i).1.val) =
      (x j).2.val ⬝ᵥ (x i).2.val + (x j).1.val ⬝ᵥ (x i).1.val +
      (x j).2.val ⬝ᵥ (writesOn ((I.erase i).erase j) x *ᵥ (x i).1.val) := by
  rw [(writes_self hi x).1,writes_split (Finset.mem_erase.mpr ⟨hne.symm,hj⟩),
    add_mulVec,dotProduct_add,dotProduct_add,vecMulVec_mulVec,dotProduct_smul,unit_dot]
  simp [add_assoc]
end CausalEraseGatesRaiseLinearAttentionRecall
