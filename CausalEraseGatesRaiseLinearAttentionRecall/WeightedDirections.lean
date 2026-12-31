/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.GateVector

/-!
# Concentration at a fixed key or value during a write epoch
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
theorem weighted_apply (hb : ∀ z, |w z| ≤ B) (hr : 0 ≤ R)
    (ht : (μ).real {z | R < |w z|} ≤ p) (hp : 0 ≤ p) (ha : 0 < a)
    (k : Direction d) {A : ℝ} (hA : 0 ≤ A)
    (hu : R*A ≤ a/4)
    (hv : Fintype.card ι * (R*A)^2 +
      Fintype.card ι * ((p+2*exp (-(d:ℝ)*A^2/2)) * B^2) ≤ (a/4)^2) (s : ℝ) :
    (Measure.pi fun _ : ι => μ).real {x | a*s ≤ ‖(M x).toEuclideanLin k.val‖} ≤
      (exp (1-s) + Fintype.card ι*(p+2*exp (-(d:ℝ)*A^2/2))) * exp (5/16) := by
  let _ := spherical_probability r
  let _ := spherical_probability d
  let f : Matrix (Fin r) (Fin d) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin r) :=
    { toFun := fun Z => Z.toEuclideanLin k.val
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  have he (z : Ω) : ‖f (Y₀ z)‖ = |w z| * |⟪k.val,z.1.val⟫_ℝ| := by
    change ‖(Y₀ z).toEuclideanLin k.val‖ = _
    rw [gate_apply,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      mem_sphere_zero_iff_norm.mp z.2.property,mul_one]
  refine weighted_test (ι := ι) G hb ht hp ha f
    (pole_cost k Prod.fst measurePreserving_fst hA) ?_ ?_ hu hv s
  · intro z
    rw [he]
    exact mul_le_of_le_one_right (abs_nonneg _) (unit_overlap _ _)
  intro z hz h
  rw [he]
  exact mul_le_mul hz (le_of_not_ge h) (abs_nonneg _) hr

theorem weighted_transpose (hb : ∀ z, |w z| ≤ B) (hr : 0 ≤ R)
    (ht : (μ).real {z | R < |w z|} ≤ p) (hp : 0 ≤ p) (ha : 0 < a)
    (v : Direction r) {A : ℝ} (hA : 0 ≤ A)
    (hu : R*A ≤ a/4)
    (hv : Fintype.card ι * (R*A)^2 +
      Fintype.card ι * ((p+2*exp (-(r:ℝ)*A^2/2)) * B^2) ≤ (a/4)^2) (s : ℝ) :
    (Measure.pi fun _ : ι => μ).real {x | a*s ≤ ‖((M x)ᵀ).toEuclideanLin v.val‖} ≤
      (exp (1-s) + Fintype.card ι*(p+2*exp (-(r:ℝ)*A^2/2))) * exp (5/16) := by
  let _ := spherical_probability r
  let _ := spherical_probability d
  let f : Matrix (Fin r) (Fin d) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun Z => (Zᵀ).toEuclideanLin v.val
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  have he (z : Ω) : ‖f (Y₀ z)‖ = |w z| * |⟪v.val,z.2.val⟫_ℝ| := by
    change ‖((Y₀ z)ᵀ).toEuclideanLin v.val‖ = _
    rw [gate_transpose,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      mem_sphere_zero_iff_norm.mp z.1.property,mul_one]
  refine weighted_test (ι := ι) G hb ht hp ha f
    (pole_cost v Prod.snd measurePreserving_snd hA) ?_ ?_ hu hv s
  · intro z
    rw [he]
    exact mul_le_of_le_one_right (abs_nonneg _) (unit_overlap _ _)
  intro z hz h
  rw [he]
  exact mul_le_mul hz (le_of_not_ge h) (abs_nonneg _) hr

end CausalEraseGatesRaiseLinearAttentionRecall
