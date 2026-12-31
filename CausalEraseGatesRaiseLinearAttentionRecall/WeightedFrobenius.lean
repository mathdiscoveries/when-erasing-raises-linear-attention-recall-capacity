/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.CorrectionTest
public import CausalEraseGatesRaiseLinearAttentionRecall.SparseFrobenius

/-!
# Frobenius test of the centered correction writes
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d : ℕ} [NeZero r] [NeZero d]
  (G : Matrix (Fin r) (Fin d) ℝ) {c T R B p a u : ℝ}
local notation "Ω" => Direction d × Direction r
local notation "μ" => (Measure.prod (spherical d) (spherical r))
local notation "w" => (fun (z : Ω) => c - (r:ℝ)*d/T *
  (WithLp.ofLp (Subtype.val (Prod.snd z)) ⬝ᵥ (G *ᵥ WithLp.ofLp (Subtype.val (Prod.fst z)))))
local notation "Y₀" => (fun (z : Ω) => w z • vecMulVec
  (WithLp.ofLp (Subtype.val (Prod.snd z))) (WithLp.ofLp (Subtype.val (Prod.fst z))))

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "M" => (fun (x : ι → Ω) =>
  (∑ i, Y₀ (x i)) + ((Fintype.card ι:ℝ)/T) • G)
theorem weighted_frobenius (hb : ∀ z, |w z| ≤ B)
    (ht : (μ).real {z | R < |w z|} ≤ p) (hp : 0 ≤ p) (ha : 0 < a)
    (hu : R ≤ a/4)
    (hv : Fintype.card ι * R^2 + Fintype.card ι * (p * B^2) ≤ (a/4)^2) (s : ℝ) :
    (Measure.pi fun _ : ι => μ).real {x | a*s ≤ √(((M x)ᵀ * M x).trace)} ≤
      (exp (1-s) + Fintype.card ι*p) * exp (5/16) := by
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
  have he (z : Ω) : ‖L (Y₀ z)‖ = |w z| := by
    rw [map_smul,norm_smul,Real.norm_eq_abs,hF,sparse_rank_norm,
      mem_sphere_zero_iff_norm.mp z.1.property,mul_one]
  simp only [← hF]
  refine correction_test (ι := ι) (c := c) (T := T) G L ?_ ?_ ha hp hu hv s
  · exact fun z => (he z).trans_le (hb z)
  simpa only [he] using ht
end CausalEraseGatesRaiseLinearAttentionRecall
