/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Measurable
public import CausalEraseGatesRaiseLinearAttentionRecall.Means

/-!
# Prefix measurability of the write and erase formulas in Section 3.2
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
variable {r d m : ℕ}

/-- The matrices may use arbitrary Borel functions of the available prefix.
The Boolean selectors indicate repair times and erase epochs respectively. -/
theorem repair_gates (erase : Bool) (repair useK : Fin m → Bool)
    (offset scale : Fin m → ℝ)
    (G : (t : Fin m) → (Set.Iic t → Direction d × Direction r) → Matrix (Fin r) (Fin d) ℝ)
    (K : (t : Fin m) → (Set.Iic t → Direction d × Direction r) → Matrix (Fin d) (Fin d) ℝ)
    (hG : ∀ t i j, Measurable (fun ω => G t ω i j))
    (hK : ∀ t i j, Measurable (fun ω => K t ω i j)) :
    Admissible (r := r) (d := d) (m := m) erase fun t ω =>
      let k := (ω ⟨t,Set.mem_Iic.mpr le_rfl⟩).1.val
      let v := (ω ⟨t,Set.mem_Iic.mpr le_rfl⟩).2.val
      let b := (d:ℝ)*(d+2)/2*(k ⬝ᵥ (K t ω *ᵥ k)) - (d:ℝ)/2*(K t ω).trace
      if repair t then
        if erase ∧ useK t then (if b ∈ Set.Icc (0:ℝ) 1 then b else 0, 4)
        else (0, 4 + offset t - scale t * (v ⬝ᵥ (G t ω *ᵥ k)))
      else (0,1) := by
  intro t
  let k := fun ω : Set.Iic t → Direction d × Direction r => (ω ⟨t,Set.mem_Iic.mpr le_rfl⟩).1.val
  let v := fun ω : Set.Iic t → Direction d × Direction r => (ω ⟨t,Set.mem_Iic.mpr le_rfl⟩).2.val
  have hk : ∀ j, Measurable (fun ω => k ω j) := by
    intro j
    apply Continuous.measurable
    unfold k
    fun_prop
  have hv : ∀ i, Measurable (fun ω => v ω i) := by
    intro i
    apply Continuous.measurable
    unfold v
    fun_prop
  by_cases ht : repair t
  · simp only [ht,ite_true]
    by_cases he : erase ∧ useK t
    · simp only [ite_eq_left he]
      let b := fun ω => (d:ℝ)*(d+2)/2*(k ω ⬝ᵥ (K t ω *ᵥ k ω)) - (d:ℝ)/2*(K t ω).trace
      have hb : Measurable b := by
        refine Measurable.sub (measurable_const.mul ?_) (measurable_const.mul ?_)
        · exact Finset.measurable_fun_sum Finset.univ fun i _ =>
            (hk i).mul (Finset.measurable_fun_sum Finset.univ fun j _ =>
              (hK t i j).mul (hk j))
        · exact Finset.measurable_fun_sum Finset.univ fun i _ => hK t i i
      refine ⟨(Measurable.ite (measurableSet_Icc.preimage hb) hb measurable_const).prodMk
        measurable_const, fun ω => ⟨?_,fun h => by simp [he.1] at h⟩⟩
      split
      · assumption
      · exact ⟨le_rfl,zero_le_one⟩
    · simp only [ite_eq_right he]
      refine ⟨measurable_const.prodMk (measurable_const.sub (measurable_const.mul ?_)),
        fun _ => ⟨⟨le_rfl,zero_le_one⟩,fun _ => trivial⟩⟩
      exact Finset.measurable_fun_sum Finset.univ fun i _ =>
        (hv i).mul (Finset.measurable_fun_sum Finset.univ fun j _ =>
          (hG t i j).mul (hk j))
  · simp only [ite_eq_right ht]
    exact ⟨measurable_const,fun _ => ⟨⟨le_rfl,zero_le_one⟩,fun _ => trivial⟩⟩

end CausalEraseGatesRaiseLinearAttentionRecall
