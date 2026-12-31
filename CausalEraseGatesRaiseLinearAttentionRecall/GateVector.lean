/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.WeightedTest

/-!
# Scalar factors in the column and transpose tests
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
variable (hb : ∀ z, |w z| ≤ B) (hr : 0 ≤ R)
    (ht : (μ).real {z | R < |w z|} ≤ p) (hp : 0 ≤ p) (ha : 0 < a)

omit [NeZero r] [NeZero d] in
theorem gate_apply (z : Ω) (k : Direction d) :
    (Y₀ z).toEuclideanLin k.val = w z • (⟪k.val,z.1.val⟫_ℝ • z.2.val) := by
  simp only [map_smul,LinearMap.smul_apply]
  congr 1
  ext j
  simp [vecMulVec_mulVec,EuclideanSpace.inner_eq_star_dotProduct,mul_comm]

omit [NeZero r] [NeZero d] in
theorem gate_transpose (z : Ω) (v : Direction r) :
    ((Y₀ z)ᵀ).toEuclideanLin v.val = w z • (⟪v.val,z.2.val⟫_ℝ • z.1.val) := by
  simp only [transpose_smul,transpose_vecMulVec,map_smul,LinearMap.smul_apply]
  congr 1
  ext j
  simp [vecMulVec_mulVec,EuclideanSpace.inner_eq_star_dotProduct,mul_comm]

theorem unit_overlap {q : ℕ} (v y : Direction q) : |⟪v.val,y.val⟫_ℝ| ≤ 1 := by
  simpa only [mem_sphere_zero_iff_norm.mp v.property,mem_sphere_zero_iff_norm.mp y.property,
    one_mul] using abs_real_inner_le_norm v.val y.val

omit [NeZero r] [NeZero d] in
theorem pole_cost {q : ℕ} [NeZero q] (k : Direction q) (F : Ω → Direction q)
    (hF : MeasurePreserving F μ (spherical q)) {A : ℝ} (hA : 0 ≤ A) :
    (μ).real {z | A ≤ |⟪k.val,(F z).val⟫_ℝ|} ≤ 2*exp (-(q:ℝ)*A^2/2) := by
  let _ := spherical_probability q
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (hF.measure_preimage_le
    {t | A ≤ |⟪k.val,t.val⟫_ℝ|})).trans (abs_cap k hA)

end CausalEraseGatesRaiseLinearAttentionRecall
