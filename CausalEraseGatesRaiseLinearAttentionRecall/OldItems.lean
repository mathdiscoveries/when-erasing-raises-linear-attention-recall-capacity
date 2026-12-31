/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Split

/-!
# Simultaneous exclusions for the diagonal score and the transpose readout
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix
open scoped InnerProductSpace RealInnerProductSpace Matrix.Norms.Frobenius
variable {m r d q : ℕ} {ϑ a η H κ : ℝ}
  {y : Fin m → Direction d} {x : Fin m → Direction r}


theorem old_items (hm : 0 < m) (hϑ : 0 < ϑ)
    {T : ℝ} (ht : 2/√ϑ ≤ T) (hH : H ≤ 1/2) (h : (y,x) ∉ flatFailure r d m T H κ)
    (hx : ∀ v : Direction r, projectionEnergy x Finset.univ v.val ≤ 2*m)
    (S : Matrix (Fin r) (Fin d) ℝ) (hf : 0 < ‖S‖) :
    ∃ s : Finset (Fin m), (1-2*ϑ)*m ≤ (s.card:ℝ) ∧
      ∀ i ∈ s, |(x i).val ⬝ᵥ (S *ᵥ (y i).val)| ≤ 2/√ϑ*‖S‖/√m ∧
        (r:ℝ)*(∑ b, (Sᵀ *ᵥ (x i).val) b ^ 2) ≤ 2*‖S‖^2/ϑ := by
  let u := Finset.univ.filter fun i => 2/√ϑ*‖S‖/√m < |(x i).val ⬝ᵥ (S *ᵥ (y i).val)|
  let e (i : Fin m) := (r:ℝ)*(∑ b, (Sᵀ *ᵥ (x i).val) b ^ 2)
  let v := Finset.univ.filter fun i => 2*‖S‖^2/ϑ < e i
  have hu : (u.card:ℝ) < ϑ*m := large_scores hm hϑ ht hH h S
  have hcov : ∀ z : Direction r, projectionEnergy x Finset.univ z.val ∈ Set.Icc (0:ℝ) (2*m) :=
    fun z => ⟨by unfold projectionEnergy; positivity,hx z⟩
  have he := (matrix_energy hcov Sᵀ).2
  rw [frobenius_norm_transpose] at he
  have hv : (v.card:ℝ) ≤ ϑ*m := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < 2*‖S‖^2/ϑ)
    calc
      _ = ∑ _i ∈ v, 2*‖S‖^2/ϑ := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ ∑ i ∈ v, e i := Finset.sum_le_sum fun _ hi => (Finset.mem_filter.mp hi).2.le
      _ ≤ ∑ i, e i := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun _ _ _ => by unfold e; positivity)
      _ ≤ 2*m*‖S‖^2 := he
      _ = _ := by field_simp
  refine ⟨Finset.univ \ (u ∪ v),?_,?_⟩
  · have hh : ((Finset.univ \ (u ∪ v)).card:ℝ) + (u ∪ v).card = m := by
      exact_mod_cast (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (u ∪ v))).trans
        (Finset.card_univ.trans (Fintype.card_fin _))
    have hh' : ((u ∪ v).card:ℝ) ≤ u.card + (v.card:ℝ) := by
      exact_mod_cast Finset.card_union_le u v
    linarith
  · intro i hi
    have hn := (Finset.mem_sdiff.mp hi).2
    simp only [u,v,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,
      not_or,not_lt] at hn
    exact hn

end CausalEraseGatesRaiseLinearAttentionRecall
