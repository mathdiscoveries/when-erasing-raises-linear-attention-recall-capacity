/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.WriteDeletion

/-!
# Cost of restoring the drift and the omitted row term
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

/-- A bound on the centered error gives a bound on the change,
charging at most the entire drift. -/
theorem charge_drift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X Z : E} {b u v : ℝ} (hb : 0 ≤ b ∧ b ≤ 1) (hX : ‖X + b • Z‖ ≤ u)
    (hZ : ‖Z‖ ≤ v) : ‖X‖ ≤ u+v := by
  have h : ‖b • Z‖ ≤ v := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hb.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hb.2).trans hZ
  exact (le_of_eq (congrArg norm (add_sub_cancel_right X (b • Z)).symm)).trans
    ((norm_sub_le _ _).trans (add_le_add hX h))

theorem write_image_error (i : Fin m) {u v : ℝ}
    (hn : ‖(N (J.erase i)).toEuclideanLin (K i)‖ ≤ u)
    (hg : ‖G.toEuclideanLin (K i)‖ ≤ v) :
    ‖(S J).toEuclideanLin (K i) - (if i ∈ J then w i else 0) • V i‖ ≤ u+v := by
  rw [write_column_split]
  exact charge_drift (erase_fraction J _ (Finset.erase_subset i J))
    (by simpa only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply] using hn) hg

theorem write_adjoint_error (i : Fin m) {u v R : ℝ} (hr : 0 ≤ R)
    (hw : ∀ t ∈ J, |w t| ≤ R)
    (hn : ‖((N (J.erase i))ᵀ).toEuclideanLin (V i)‖ ≤ u)
    (hg : ‖(Gᵀ).toEuclideanLin (V i)‖ ≤ v) :
    ‖((S J)ᵀ).toEuclideanLin (V i)‖ ≤ u+v+R := by
  rw [write_row_split]
  refine (norm_add_le _ _).trans (add_le_add
    (charge_drift (erase_fraction J _ (Finset.erase_subset i J)) ?_ hg) ?_)
  · simpa only [transpose_add,transpose_smul,map_add,map_smul,LinearMap.add_apply,
      LinearMap.smul_apply] using hn
  rw [norm_smul,Real.norm_eq_abs,mem_sphere_zero_iff_norm.mp (x i).1.property,mul_one]
  split
  · exact hw i (by assumption)
  rwa [abs_zero]

theorem write_norm_errors {a b u v : ℝ}
    (hn : √(((N J)ᵀ * N J).trace) ≤ a) (ho : ‖N J‖ ≤ b)
    (hg : √((Gᵀ*G).trace) ≤ u) (hv : ‖G‖ ≤ v) :
    √(((S J)ᵀ * S J).trace) ≤ a+u ∧ ‖S J‖ ≤ b+v := by
  have h := erase_fraction J J (Finset.Subset.refl _)
  refine ⟨?_,charge_drift h ho hv⟩
  let L : Matrix (Fin r) (Fin d) ℝ →ₗ[ℝ] PiLp 2 (fun _ : Fin r => EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun Z => WithLp.toLp 2 fun i => WithLp.toLp 2 (Z i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hF (Z) : ‖L Z‖ = √((Zᵀ*Z).trace) := by
    rw [PiLp.norm_eq_of_L2]
    congr 1
    change (∑ i, ‖(WithLp.toLp 2 (Z i) : EuclideanSpace ℝ (Fin d))‖ ^ 2) = _
    simp only [PiLp.norm_sq_eq_of_L2,trace,diag_apply,mul_apply,transpose_apply,
      Real.norm_eq_abs,sq_abs]
    rw [Finset.sum_comm]
    simp [sq]
  rw [← hF] at hn hg ⊢
  rw [map_add,map_smul] at hn
  exact charge_drift h hn hg
end CausalEraseGatesRaiseLinearAttentionRecall
