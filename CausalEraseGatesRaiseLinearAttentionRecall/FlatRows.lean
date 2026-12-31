/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.FlatNet
public import CausalEraseGatesRaiseLinearAttentionRecall.FlatTail

/-!
# Projected rows of a flat matrix combination as a function of its coefficients
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
variable {r d m l : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin r)
local notation "K" => EuclideanSpace ℝ (Fin d)
local notation "E" => EuclideanSpace ℝ (Fin l)

/-- Row b is the sum of keys weighted by the coefficients and by the
projection of each value onto column b of X. -/
@[expose] noncomputable def flatRows (y : Fin m → Direction d) (x : Fin m → Direction r)
    (X : E →L[ℝ] V) : (Fin m → ℝ) →ₗ[ℝ] PiLp 2 (fun _ : Fin l => K) where
  toFun a := WithLp.toLp 2 fun b => ∑ i,
    (a i*⟪X (EuclideanSpace.basisFun (Fin l) ℝ b),(x i).val⟫_ℝ) • (y i).val
  map_add' := by
    intro a b
    apply PiLp.ext
    intro j
    simp [add_mul,add_smul,Finset.sum_add_distrib]
  map_smul' := by
    intro c a
    apply PiLp.ext
    intro j
    simp [Finset.smul_sum,smul_smul,mul_assoc]

theorem columns_bound {X : E →L[ℝ] V} (hX : ‖X‖ ≤ 1) (c : Fin l → ℝ) :
    ‖∑ b, c b • X (EuclideanSpace.basisFun (Fin l) ℝ b)‖^2 ≤ ∑ b, (c b)^2 := by
  let e := EuclideanSpace.basisFun (Fin l) ℝ
  let u : E := WithLp.toLp 2 c
  have h : ‖X (e.repr.symm u)‖ ≤ ‖u‖ :=
    (X.le_opNorm _).trans (by rw [LinearIsometryEquiv.norm_map]
                              exact (mul_le_mul_of_nonneg_right hX (norm_nonneg _)).trans_eq
                                (one_mul _))
  rw [← e.sum_repr_symm] at h
  refine le_trans ?_ ((pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq ?_)
  · simp [map_sum,e,u]
  · simp [PiLp.norm_sq_eq_of_L2,u]

theorem flat_transfer {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : (Fin m → ℝ) →ₗ[ℝ] F) {T ζ : ℝ} (hT : 1 ≤ T) (hζ : ζ ∈ Set.Ico (0:ℝ) 1)
    {s : Finset (FlatCoefficients m T)}
    (hs : ∀ a : FlatCoefficients m T, ∃ b ∈ s, ∃ c : FlatCoefficients m T,
      a.val = b.val + ζ • c.val)
    {A : ℝ} (ha : ∀ b ∈ s, ‖L b.val‖ ≤ (1-ζ)*A) (a : FlatCoefficients m T) :
    ‖L a.val‖ ≤ A := by
  refine absorb_net (f := fun c : FlatCoefficients m T => ‖L c.val‖) ?_ hζ ?_ ha a
  · refine ⟨‖L.toContinuousLinearMap‖ * (T/√m),?_⟩
    rintro _ ⟨b,rfl⟩
    have ht : 0 < T := by linarith
    have h : ‖b.val‖ ≤ T/√m := (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      fun i => by simpa only [Real.norm_eq_abs] using b.property.2 i
    exact (L.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  intro c
  obtain ⟨b,hb,d,he⟩ := hs c
  refine ⟨b,hb,d,?_⟩
  rw [he,map_add,map_smul]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul,Real.norm_of_nonneg hζ.1]

end CausalEraseGatesRaiseLinearAttentionRecall
