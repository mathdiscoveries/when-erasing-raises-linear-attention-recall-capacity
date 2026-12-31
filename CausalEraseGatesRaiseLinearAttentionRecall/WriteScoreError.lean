/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.WriteDeletion

/-!
# Restoring omitted indices in a write-epoch score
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

local notation "score" => (fun (Z : Matrix (Fin r) (Fin d) ℝ) i j =>
  ⟪V j,Matrix.toEuclideanLin Z (K i)⟫_ℝ)

/-- The term at j is controlled by key coherence alone. The term
at i is retained explicitly, also in the diagonal case. -/
theorem write_pair_split (i j : Fin m) :
    score (S J) i j - (if i ∈ J then w i else 0) * ⟪V j,V i⟫_ℝ =
      score (S ((J.erase i).erase j)) i j +
        (if j ∈ J.erase i then w j * ⟪K i,K j⟫_ℝ else 0) := by
  rw [← real_inner_smul_right,← inner_sub_right,write_column_split,
    write_deletion (J.erase i) x w j,map_add,LinearMap.add_apply,inner_add_right]
  congr 1
  by_cases h : j ∈ J.erase i
  · rw [ite_eq_left h,ite_eq_left h]
    have hv : (Y j).toEuclideanLin (K i) = w j • (⟪K i,K j⟫_ℝ • V j) := by
      rw [map_smul,LinearMap.smul_apply]
      congr 1
      ext l
      simp [vecMulVec_mulVec,EuclideanSpace.inner_eq_star_dotProduct,mul_comm]
    rw [hv,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.mp (x j).2.property,one_pow,mul_one]
  simp [h]

theorem write_score_error (hJ : 0 < J.card) (i j : Fin m) {ρ A R u e : ℝ}
    (hA : 0 ≤ A) (hR : 0 ≤ R)
    (hw : ∀ t ∈ J, |w t| ≤ R)
    (hk : ∀ t, i ≠ t → |⟪K i,K t⟫_ℝ| ≤ A)
    (hg : |score G i j - ρ| ≤ e)
    (hn : |score (N ((J.erase i).erase j)) i j| ≤ u) :
    |score (S J) i j - (if i ∈ J then w i else 0)*⟪V j,V i⟫_ℝ + ρ| ≤
      u + R*A + e + 2/(J.card:ℝ)*|ρ| := by
  let I := (J.erase i).erase j
  have ha := erase_fraction J I ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  have h1 : |α I * (score G i j - ρ)| ≤ e := by
    rw [abs_mul,abs_of_nonneg ha.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha.2).trans hg
  have h2 : |(1-α I)*ρ| ≤ 2/(J.card:ℝ)*|ρ| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (erase_two_fraction J hJ i j) (abs_nonneg _)
  have h3 : |if j ∈ J.erase i then w j * ⟪K i,K j⟫_ℝ else 0| ≤ R*A := by
    split
    · next h =>
      rw [abs_mul]
      exact mul_le_mul (hw j (Finset.mem_erase.mp h).2)
        (hk j (Finset.mem_erase.mp h).1.symm) (abs_nonneg _) hR
    simpa using mul_nonneg hR hA
  rw [write_pair_split]
  have hn' : |score (S I) i j + α I * score G i j| ≤ u := by
    simpa only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,inner_add_right,
      real_inner_smul_right] using hn
  change |score (S I) i j + _ + ρ| ≤ _
  generalize (if j ∈ J.erase i then w j * ⟪K i,K j⟫_ℝ else 0) = z at h3 ⊢
  rw [abs_le] at h1 h2 h3 hn' ⊢
  constructor <;> linarith
end CausalEraseGatesRaiseLinearAttentionRecall
