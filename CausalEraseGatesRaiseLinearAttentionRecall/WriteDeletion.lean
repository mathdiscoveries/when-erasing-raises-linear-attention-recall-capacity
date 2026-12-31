/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.GateVector

/-!
# Size of the drift and isolated terms after deleting indices
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d m : ℕ} (J : Finset (Fin m)) (x : Sample r d m)
    (w : Fin m → ℝ) (G : Matrix (Fin r) (Fin d) ℝ)
local notation "K" => (fun i => Subtype.val (Prod.fst (x i)))
local notation "V" => (fun i => Subtype.val (Prod.snd (x i)))
local notation "Y" => (fun i => w i • vecMulVec (WithLp.ofLp (V i)) (WithLp.ofLp (K i)))
local notation "S" => (fun (I : Finset (Fin m)) => ∑ t ∈ I, Y t)
local notation "α" => (fun (I : Finset (Fin m)) => (Finset.card I:ℝ)/Finset.card J)
local notation "N" => (fun (I : Finset (Fin m)) => S I + (α I) • G)

theorem erase_fraction (I : Finset (Fin m)) (hI : I ⊆ J) :
    0 ≤ α I ∧ α I ≤ 1 := by
  have h : (I.card:ℝ) ≤ J.card := by exact_mod_cast Finset.card_le_card hI
  exact ⟨by positivity,div_le_one_of_le₀ h (Nat.cast_nonneg _)⟩

theorem erase_two_fraction (hJ : 0 < J.card) (i j : Fin m) :
    |1 - α ((J.erase i).erase j)| ≤ 2/(J.card:ℝ) := by
  have hi := (erase_fraction J _ ((Finset.erase_subset j (J.erase i)).trans
    (Finset.erase_subset i J))).2
  rw [abs_of_nonneg (sub_nonneg.mpr hi)]
  have h : (J.card:ℝ) ≤ ((J.erase i).erase j).card + (2:ℝ) := by
    norm_cast
    have aux (A : Finset (Fin m)) (k : Fin m) : A.card ≤ (A.erase k).card+1 := by
      by_cases h : k ∈ A
      · rw [Finset.card_erase_of_mem h]; omega
      simp [Finset.erase_eq_of_notMem h]
    have := aux J i
    have := aux (J.erase i) j
    omega
  have hj : 0 < (J.card:ℝ) := by exact_mod_cast hJ
  field_simp
  linarith

theorem write_deletion (i : Fin m) :
    S J = S (J.erase i) + (if i ∈ J then Y i else 0) := by
  by_cases h : i ∈ J
  · rw [ite_eq_left h]
    exact (Finset.sum_erase_add _ _ h).symm
  simp [h]

theorem write_column_split (i : Fin m) :
    (S J).toEuclideanLin (K i) - (if i ∈ J then w i else 0) • V i =
      (S (J.erase i)).toEuclideanLin (K i) := by
  rw [write_deletion J x w i,map_add,LinearMap.add_apply]
  by_cases h : i ∈ J
  · rw [ite_eq_left h,ite_eq_left h,sub_eq_iff_eq_add]
    congr 1
    ext l
    simp [vecMulVec_mulVec,unit_dot]
  simp [h]

theorem write_row_split (i : Fin m) :
    ((S J)ᵀ).toEuclideanLin (V i) =
      ((S (J.erase i))ᵀ).toEuclideanLin (V i) +
        (if i ∈ J then w i else 0) • K i := by
  rw [write_deletion J x w i,transpose_add,map_add,LinearMap.add_apply]
  by_cases h : i ∈ J
  · rw [ite_eq_left h,ite_eq_left h]
    congr 1
    ext l
    simp [transpose_smul,transpose_vecMulVec,vecMulVec_mulVec,unit_dot]
  simp [h]
end CausalEraseGatesRaiseLinearAttentionRecall
