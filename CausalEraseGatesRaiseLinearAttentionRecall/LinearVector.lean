/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Interference
public import CausalEraseGatesRaiseLinearAttentionRecall.GaussianTail

/-!
# Linear transforms of projected sums with independent spherical values
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
variable {r m d l : ℕ} [NeZero r]
local notation "V" => EuclideanSpace ℝ (Fin r)

theorem product_linear (f : Fin m → V) :
    (∫ x, Real.exp (∑ i, ⟪f i,(x i).val⟫_ℝ)
      ∂(Measure.pi fun _ : Fin m => spherical r)) ≤
    Real.exp ((∑ i, ‖f i‖^2)/(2*r)) := by
  let _ := spherical_probability r
  rw [Finset.sum_div]
  simp_rw [Real.exp_sum]
  rw [integral_fintype_prod_eq_prod
    (fun i : Fin m => fun x : Direction r => Real.exp ⟪f i,x.val⟫_ℝ)]
  exact Finset.prod_le_prod₀ (fun _ _ => integral_nonneg fun _ => (Real.exp_pos _).le)
    fun i _ => by simpa only [one_mul] using linear_mgf (f i) 1

omit [NeZero r] in
/-- Deterministic reordering of the linear functional tested in §4.1(ii). -/
theorem rearrange_test (X : Fin l → V) (A : Fin m → Fin d → ℝ)
    (t : Fin l × Fin d → ℝ) (x : Fin m → Direction r) :
    ∑ j, t j * (∑ i, A i j.2 * ⟪X j.1,(x i).val⟫_ℝ) =
      ∑ i, ⟪∑ b, (∑ k, t (b,k)*A i k) • X b,(x i).val⟫_ℝ := by
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum,sum_inner,real_inner_smul_left,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i b => ∑ k, t (b,k)*(A i k*⟪X b,(x i).val⟫_ℝ))]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_comm

theorem projected_linear {X : Fin l → V} (hX : ∀ c : Fin l → ℝ,
    ‖∑ b, c b • X b‖^2 ≤ ∑ b, (c b)^2)
    {A : Fin m → Fin d → ℝ} {w : Fin d → ℝ}
    (hA : ∀ c : Fin d → ℝ, ∑ i, (∑ k, c k*A i k)^2 ≤ ∑ k, w k*(c k)^2)
    (t : Fin l × Fin d → ℝ) :
    (∫ x, Real.exp (∑ j, t j * (∑ i, A i j.2 * ⟪X j.1,(x i).val⟫_ℝ))
      ∂(Measure.pi fun _ : Fin m => spherical r)) ≤
      Real.exp (∑ j, w j.2/r/2*(t j)^2) := by
  simp_rw [rearrange_test X A t]
  refine (product_linear (fun i => ∑ b, (∑ k, t (b,k)*A i k) • X b)).trans
    (Real.exp_le_exp.mpr ?_)
  have hu := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    hX (fun b => ∑ k, t (b,k)*A i k)
  rw [Finset.sum_comm (f := fun i b => (∑ k, t (b,k)*A i k)^2)] at hu
  have hv := hu.trans (Finset.sum_le_sum fun b _ => hA (fun k => t (b,k)))
  refine (div_le_div_of_nonneg_right hv (by positivity : (0:ℝ) ≤ 2*r)).trans_eq ?_
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => ?_
  ring

end CausalEraseGatesRaiseLinearAttentionRecall
