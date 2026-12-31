/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.WeightedDirections

/-!
# Two fixed directions for the score test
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
theorem weighted_score (hb : ∀ z, |w z| ≤ B) (hr : 0 ≤ R)
    (ht : (μ).real {z | R < |w z|} ≤ p) (hp : 0 ≤ p) (ha : 0 < a)
    (k : Direction d) (v : Direction r) {A L : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hu : R*A*L ≤ a/4)
    (hv : Fintype.card ι * (R*A*L)^2 +
      Fintype.card ι * ((p+(2*exp (-(d:ℝ)*A^2/2)+2*exp (-(r:ℝ)*L^2/2))) * B^2) ≤ (a/4)^2)
    (s : ℝ) :
    (Measure.pi fun _ : ι => μ).real {x | a*s ≤ |⟪v.val,(M x).toEuclideanLin k.val⟫_ℝ|} ≤
      (exp (1-s) + Fintype.card ι*(p+(2*exp (-(d:ℝ)*A^2/2)+2*exp (-(r:ℝ)*L^2/2)))) *
        exp (5/16) := by
  let _ := spherical_probability r
  let _ := spherical_probability d
  let f : Matrix (Fin r) (Fin d) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun Z => ⟪v.val,Z.toEuclideanLin k.val⟫_ℝ
      map_add' := by intros; simp [inner_add_right]
      map_smul' := by intros; simp [real_inner_smul_right] }
  have he (z : Ω) : ‖f (Y₀ z)‖ = |w z| * |⟪k.val,z.1.val⟫_ℝ| * |⟪v.val,z.2.val⟫_ℝ| := by
    change ‖⟪v.val,(Y₀ z).toEuclideanLin k.val⟫_ℝ‖ = _
    rw [gate_apply,real_inner_smul_right,real_inner_smul_right,Real.norm_eq_abs,
      abs_mul,abs_mul,mul_assoc]
  have hk := pole_cost (r := r) (d := d) k Prod.fst (measurePreserving_fst) hA
  have hl := pole_cost (r := r) (d := d) v Prod.snd (measurePreserving_snd) hL
  simp only [← Real.norm_eq_abs]
  refine weighted_test (ι := ι) G hb ht hp ha f
    ((measureReal_union_le _ _).trans (add_le_add hk hl)) ?_ ?_ hu hv s
  · intro z
    rw [he]
    exact (mul_le_of_le_one_right (by positivity) (unit_overlap _ _)).trans
      (mul_le_of_le_one_right (abs_nonneg _) (unit_overlap _ _))
  intro z hz h
  rw [he]
  exact mul_le_mul (mul_le_mul hz (le_of_not_ge fun h' => h (.inl h')) (abs_nonneg _) hr)
    (le_of_not_ge fun h' => h (.inr h')) (abs_nonneg _) (mul_nonneg hr hA)
end CausalEraseGatesRaiseLinearAttentionRecall
