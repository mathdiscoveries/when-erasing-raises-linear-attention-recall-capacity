/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.FlatRows
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Transferring bounds over a net of linear contractions
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open scoped InnerProductSpace RealInnerProductSpace
variable {r d m l : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin r)
local notation "K" => EuclideanSpace ℝ (Fin d)
local notation "E" => EuclideanSpace ℝ (Fin l)

theorem operator_net :
    ∃ s : Finset {X : E →L[ℝ] V // ‖X‖ ≤ 1}, (s.card:ℝ) ≤ 5^(l*r) ∧
      ∀ X : E →L[ℝ] V, ‖X‖ ≤ 1 → ∃ Y ∈ s, ‖X-Y.val‖ ≤ 1/2 := by
  have hd : Module.finrank ℝ (E →L[ℝ] V) = l*r := by
    have h : (E →ₗ[ℝ] V) ≃ₗ[ℝ] (E →L[ℝ] V) := LinearMap.toContinuousLinearMap
    rw [← h.finrank_eq,Module.finrank_linearMap]
    simp
  obtain ⟨s,hs,hc⟩ := ball_net (fun X : {X : E →L[ℝ] V // ‖X‖ ≤ 1} => X.val)
    one_pos (fun X => X.property) (show (0:ℝ) < 1/2 by norm_num)
  rw [hd] at hs
  refine ⟨s,hs.trans_eq (by norm_num),fun X hX => ?_⟩
  simpa only [dist_eq_norm] using hc ⟨X,hX⟩

theorem operator_transfer {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : G →ₗ[ℝ] F) {s : Finset {X : G // ‖X‖ ≤ 1}}
    (hs : ∀ X : G, ‖X‖ ≤ 1 → ∃ Y ∈ s, ‖X-Y.val‖ ≤ 1/2)
    {A : ℝ} (ha : ∀ Y ∈ s, ‖L Y.val‖ ≤ A/2) (X : G) (hX : ‖X‖ ≤ 1) :
    ‖L X‖ ≤ A := by
  refine absorb_net (f := fun Y : {X : G // ‖X‖ ≤ 1} => ‖L Y.val‖)
    (s := s) ?_ (show (1/2:ℝ) ∈ Set.Ico 0 1 by norm_num) ?_ ?_ ⟨X,hX⟩
  · refine ⟨‖L.toContinuousLinearMap‖,?_⟩
    rintro _ ⟨Y,rfl⟩
    exact (L.toContinuousLinearMap.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left Y.property (norm_nonneg _)).trans_eq (mul_one _))
  · intro Y
    obtain ⟨Z,hZ,he⟩ := hs Y.val Y.property
    refine ⟨Z,hZ,⟨(2:ℝ) • (Y.val-Z.val),?_⟩,?_⟩
    · rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
      linarith
    · dsimp
      rw [map_smul,map_sub,norm_smul,Real.norm_of_nonneg (by norm_num)]
      linarith [norm_sub_norm_le (L Y.val) (L Z.val)]
  · intro Y hY
    linarith [ha Y hY]

end CausalEraseGatesRaiseLinearAttentionRecall
