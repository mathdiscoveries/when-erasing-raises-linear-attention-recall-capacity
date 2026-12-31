/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Main
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Witnesses and tests for the recall problem

The sequence witness uses equal, growing dimensions. Two orthogonal
key-value pairs test strict recall, and a collision among three scalar
values tests the initial-interval definition of capacity.
-/

@[expose] public section
noncomputable section
namespace CausalEraseGatesRaiseLinearAttentionRecall.Sanity

open MeasureTheory Filter Topology Matrix

/-- The dichotomy and capacity bounds share this dimension witness. -/
theorem causal_linear_attention_erasure_dichotomy_nonvacuous :
    ∃ ε : ℝ, ∃ _ : ε ∈ Set.Ioo 0 1,
    ∃ r d : ℕ → ℕ, ∃ _ : Tendsto d atTop atTop,
    ∃ _ : ∀ n, (d n : ℝ) ^ ε ≤ (r n : ℝ) ∧ (r n : ℝ) ≤ (d n : ℝ) ^ (1 / ε), True := by
  refine ⟨1/2, by norm_num, fun n => n + 2, fun n => n + 2,
    tendsto_add_atTop_nat 2, ?_, trivial⟩
  intro n
  have h : (1 : ℝ) ≤ ↑(n + 2 : ℕ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
  exact ⟨Real.rpow_le_self_of_one_le h (by norm_num), Real.self_le_rpow_of_one_le h (by norm_num)⟩

theorem achieving_schedules_nonvacuous :
    ∃ ε : ℝ, ∃ _ : ε ∈ Set.Ioo 0 1,
    ∃ r d : ℕ → ℕ, ∃ _ : Tendsto d atTop atTop,
    ∃ _ : ∀ n, (d n : ℝ) ^ ε ≤ (r n : ℝ) ∧ (r n : ℝ) ≤ (d n : ℝ) ^ (1 / ε),
    ∃ _ : Bool, ∃ δ : ℝ, ∃ _ : δ ∈ Set.Ioo 0 1, True := by
  obtain ⟨ε,hε,r,d,hd,hpoly,_⟩ := causal_linear_attention_erasure_dichotomy_nonvacuous
  exact ⟨ε,hε,r,d,hd,hpoly,false, 1/2, by norm_num,trivial⟩

theorem proposed_ceiling_fails_nonvacuous :
    ∃ ε : ℝ, ∃ _ : ε ∈ Set.Ioo 0 1,
    ∃ r d : ℕ → ℕ, ∃ _ : Tendsto d atTop atTop,
    ∃ _ : ∀ n, (d n : ℝ) ^ ε ≤ (r n : ℝ) ∧ (r n : ℝ) ≤ (d n : ℝ) ^ (1 / ε),
    ∃ δ : ℝ, ∃ _ : δ ∈ Set.Ioo 0 0.92, ∃ _ : Bool, True := by
  obtain ⟨ε,hε,r,d,hd,hpoly,_⟩ := causal_linear_attention_erasure_dichotomy_nonvacuous
  exact ⟨ε,hε,r,d,hd,hpoly,1/2, by norm_num, true,trivial⟩

theorem strict_gain_nonvacuous :
    ∃ ε : ℝ, ∃ _ : ε ∈ Set.Ioo 0 1,
    ∃ r d : ℕ → ℕ, ∃ _ : Tendsto d atTop atTop,
    ∃ _ : ∀ n, (d n : ℝ) ^ ε ≤ (r n : ℝ) ∧ (r n : ℝ) ≤ (d n : ℝ) ^ (1 / ε),
    ∃ ρ : ℝ, ∃ _ : 0 < ρ, ∃ _ : Tendsto
      (fun n => Real.log (r n : ℝ) / Real.log (d n : ℝ)) atTop (𝓝 ρ), True := by
  refine ⟨1/2, by norm_num, fun n => n + 2, fun n => n + 2,
    tendsto_add_atTop_nat 2, ?_, 1, one_pos, ?_, trivial⟩
  intro n
  have h : (1 : ℝ) ≤ ↑(n + 2 : ℕ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
  exact ⟨Real.rpow_le_self_of_one_le h (by norm_num), Real.self_le_rpow_of_one_le h (by norm_num)⟩
  apply tendsto_const_nhds.congr'
  filter_upwards with n
  exact (div_self (Real.log_pos (by exact_mod_cast (by omega : 1 < n + 2))).ne').symm

theorem scale_comparisons_nonvacuous :
    ∃ r d : ℕ, ∃ _ : 2 ≤ r, ∃ _ : 2 ≤ d, True :=
  ⟨8, 2, by decide, le_rfl, trivial⟩

theorem gain_curve_domain :
    ∃ x : ℕ, (x : ℝ) ∈ Set.Ioc (1 : ℝ) 2 ∧ M_low (2^x) 2 = M_up (2^x) 2 :=
  ⟨2, by norm_num, (scale_comparisons 4 2 (by decide) le_rfl).2.2.1 le_rfl⟩

/-- Both slack intervals and the exponent condition hold on the diagonal. -/
theorem inner_parameters :
    ∃ δ ρ : ℝ, δ ∈ Set.Ioo (0 : ℝ) 1 ∧ δ ∈ Set.Ioo (0 : ℝ) 0.92 ∧ 0 < ρ ∧
      (∀ n : ℕ, M_low (n+2) (n+2) = M_write (n+2) (n+2)) ∧
      Tendsto (fun n : ℕ => Real.log (↑(n + 2 : ℕ) : ℝ) / Real.log (↑(n + 2 : ℕ) : ℝ))
        atTop (𝓝 ρ) := by
  refine ⟨1/2, 1, by norm_num, by norm_num, one_pos, by simp [M_low,M_write], ?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards with n
  exact (div_self (Real.log_pos (by exact_mod_cast (by omega : 1 < n + 2))).ne').symm

/-- Coordinate unit vectors for the two-dimensional examples. -/
def axis (i : Fin 2) : Direction 2 :=
  ⟨EuclideanSpace.single i 1, by
    rw [mem_sphere_zero_iff_norm]
    simp [EuclideanSpace.single]⟩

/-- Matching orthogonal keys and values. -/
def basisPairs : Sample 2 2 2 := fun i => (axis i, axis i)

/-- Use the same pair of gates at every time and history. -/
def constantGate {r d m : ℕ} (b w : ℝ) : Schedule r d m := fun _ _ => (b, w)

theorem direction_unit : ∀ x : Direction 2, ‖x.val‖ = 1 :=
  fun x => mem_sphere_zero_iff_norm.mp x.property

theorem axis_distinct : (axis 0 : Direction 2) ≠ axis 1 := by
  intro h
  have e := congrArg (fun x : Direction 2 => x.val 0) h
  norm_num [axis, EuclideanSpace.single, PiLp.single_apply] at e

theorem direction_distinct : ¬ Subsingleton (Direction 2) :=
  fun h => axis_distinct (h.elim _ _)

theorem sample_exists : Nonempty (Sample 2 2 2) := ⟨basisPairs⟩

theorem sample_varies : ¬ Subsingleton (Sample 2 2 2) := by
  intro h
  apply direction_distinct
  constructor
  intro x y
  exact congrArg (fun ω : Sample 2 2 2 => (ω 0).1)
    (h.elim (fun _ => (x, x)) (fun _ => (y, y)))

theorem schedule_exists : Nonempty (Schedule 2 2 2) := ⟨constantGate 0 1⟩

theorem schedule_varies : ¬ Subsingleton (Schedule 2 2 2) := by
  intro h
  have e := congrArg (fun g : Schedule 2 2 2 => (g 0 (fun _ => basisPairs 0)).1)
    (h.elim (constantGate 0 1) (constantGate 1 1))
  exact zero_ne_one e

theorem spherical_unit : spherical 2 Set.univ = 1 := by
  let _ := spherical_probability 2
  exact measure_univ

theorem sampleLaw_unit : sampleLaw 2 3 4 Set.univ = 1 := by
  let _ := sampleLaw_probability 2 3 4
  exact measure_univ

theorem spherical_nonzero : spherical 2 ≠ 0 := by
  let _ := spherical_probability 2
  exact IsProbabilityMeasure.ne_zero _

theorem sampleLaw_nonzero : sampleLaw 2 3 4 ≠ 0 := by
  let _ := sampleLaw_probability 2 3 4
  exact IsProbabilityMeasure.ne_zero _

theorem admissible_write (r d m : ℕ) (erase : Bool) (w : ℝ) :
    Admissible erase (constantGate (r := r) (d := d) (m := m) 0 w) :=
  fun _ => ⟨measurable_const, fun _ => ⟨⟨le_rfl, zero_le_one⟩, fun _ => rfl⟩⟩

theorem admissible_full_erase :
    Admissible true (constantGate (r := 2) (d := 2) (m := 2) 1 (-3)) :=
  fun _ => ⟨measurable_const, fun _ => ⟨⟨zero_le_one, le_rfl⟩, by simp⟩⟩

theorem full_erase_not_write_only :
    ¬ Admissible false (constantGate (r := 2) (d := 2) (m := 2) 1 (-3)) :=
  fun h => one_ne_zero (((h 0).2 (fun _ => basisPairs 0)).2 rfl)

theorem over_erase_rejected :
    ¬ Admissible true (constantGate (r := 2) (d := 2) (m := 2) 2 1) := by
  intro h
  have h' : (2 : ℝ) ≤ 1 := ((h 0).2 (fun _ => basisPairs 0)).1.2
  norm_num at h'

theorem memory_basis : memory (constantGate 0 1) basisPairs = 1 := by
  have e : List.finRange 2 = [0, 1] := by decide
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [memory, e, constantGate, basisPairs, axis, EuclideanSpace.single,
      PiLp.single_apply, Matrix.vecMulVec_apply, Matrix.one_apply]

theorem memory_nonzero : memory (constantGate 0 1) basisPairs ≠ 0 := by
  rw [memory_basis]
  exact one_ne_zero

/-- With a repeated key the final full erase leaves only the second value. -/
theorem memory_repeated_key :
    memory (constantGate 1 1) (fun i : Fin 2 => (axis 0, axis i)) =
      vecMulVec (axis 1).val (axis 0).val := by
  have e : List.finRange 2 = [0, 1] := by decide
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [memory, e, constantGate, axis, EuclideanSpace.single, PiLp.single_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMulVec_apply, Matrix.one_apply]

theorem perfect_basis : Perfect (constantGate 0 1) basisPairs := by
  intro i j h
  rw [memory_basis]
  fin_cases i <;> fin_cases j <;>
    norm_num [basisPairs, axis, EuclideanSpace.single, dotProduct, PiLp.single_apply,
      Fin.sum_univ_two] at *

theorem perfect_tie_fails (ω : Sample 2 2 2) : ¬ Perfect (constantGate 0 0) ω := by
  intro h
  have e : List.finRange 2 = [0, 1] := by decide
  have f := h 0 1 (by decide)
  simp [memory, e, constantGate] at f

theorem recallProb_zero : recallProb (constantGate (r := 2) (d := 2) (m := 2) 0 0) = 0 := by
  simp [recallProb, perfect_tie_fails]

theorem recallProb_not_one :
    recallProb (constantGate (r := 2) (d := 2) (m := 2) 0 0) ≠ 1 := by
  rw [recallProb_zero]
  exact zero_ne_one

/-- Three scalar unit values force a tie, regardless of the keys or gates. -/
theorem scalar_failure (d : ℕ) (g : Schedule 1 d 3) : recallProb g = 0 := by
  have signs (x : Direction 1) : x.val 0 = 1 ∨ x.val 0 = -1 := by
    rcases x with ⟨x, h⟩
    rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one] at h
    have h' : (x 0) ^ 2 = (1 : ℝ) ^ 2 := by simpa [Fin.sum_univ_one] using h
    exact sq_eq_sq_iff_eq_or_eq_neg.mp h'
  have impossible (ω : Sample 1 d 3) : ¬ Perfect g ω := by
    intro hp
    have different (i j : Fin 3) (hij : i ≠ j) :
        (ω i).2.val 0 ≠ (ω j).2.val 0 := by
      intro he
      have eq : (ω i).2.val = (ω j).2.val := by
        ext l
        fin_cases l
        exact he
      have e := hp i j hij
      rw [eq] at e
      exact (lt_irrefl _ e)
    have h01 := different 0 1 (by decide)
    have h02 := different 0 2 (by decide)
    have h12 := different 1 2 (by decide)
    rcases signs (ω 0).2 with a | a <;> rcases signs (ω 1).2 with b | b <;>
      rcases signs (ω 2).2 with c | c <;> simp_all
  simp [recallProb, impossible]

theorem supRecall_scalar (erase : Bool) : supRecall erase 1 2 3 = 0 := by
  have h : {p : ℝ | ∃ g : Schedule 1 2 3, Admissible erase g ∧ p = recallProb g} = {0} := by
    ext p
    constructor
    · rintro ⟨g, _, rfl⟩
      exact scalar_failure 2 g
    · rintro (rfl : p = 0)
      exact ⟨_, admissible_write 1 2 3 erase 1, (scalar_failure 2 _).symm⟩
  rw [supRecall, h, csSup_singleton]

theorem supRecall_not_one : supRecall true 1 2 3 ≠ 1 := by
  rw [supRecall_scalar]
  exact zero_ne_one

theorem feasible_one (erase : Bool) (r d : ℕ) : 1 ∈ feasible erase r d := by
  intro m hm hk
  omega

theorem feasible_scalar (erase : Bool) : 3 ∉ feasible erase 1 2 := by
  intro h
  obtain ⟨g, _, hprob⟩ := h 3 (by decide) le_rfl
  rw [scalar_failure] at hprob
  norm_num at hprob

theorem capacity_scalar (erase : Bool) : capacity erase 1 2 ≤ 2 := by
  apply csSup_le ⟨1, feasible_one erase 1 2⟩
  intro k hk
  by_contra! h
  exact feasible_scalar erase (fun m hm h3 => hk m hm (h3.trans h))

theorem capacity_scalar_not_three : capacity true 1 2 ≠ 3 :=
  ne_of_lt (Nat.lt_succ_of_le (capacity_scalar true))

theorem write_scale_positive : 0 < M_write 3 2 := by
  unfold M_write
  norm_num
  positivity

theorem write_scale_nonzero : M_write 3 2 ≠ 0 := write_scale_positive.ne'

theorem upper_scale_positive : 0 < M_up 3 2 := by
  unfold M_up
  norm_num
  positivity

theorem upper_scale_nonzero : M_up 3 2 ≠ 0 := upper_scale_positive.ne'

theorem lower_scale_square : M_low 2 2 = M_write 2 2 := by
  simp [M_low, M_write]

theorem lower_scale_nonzero : M_low 8 2 ≠ 0 := by
  unfold M_low
  norm_num
  positivity

theorem proposed_scale_positive : 0 < M_causal 2 2 := by
  unfold M_causal
  norm_num
  positivity

theorem proposed_scale_nonzero : M_causal 2 2 ≠ 0 := proposed_scale_positive.ne'

theorem empty_energy : projectionEnergy (axis : Fin 2 → Direction 2) ∅ (axis 0).val = 0 := by
  simp [projectionEnergy]

theorem axis_energy_nonzero : projectionEnergy (axis : Fin 2 → Direction 2) {0} (axis 0).val ≠ 0 := by
  simp [projectionEnergy]

theorem flat_zero : Nonempty (FlatCoefficients 1 (M_write 3 2)) :=
  ⟨⟨0,by simp [write_scale_positive.le]⟩⟩

theorem flat_negative : ¬ Nonempty (FlatCoefficients 1 (-M_write 3 2)) := by
  rintro ⟨a⟩
  have h := a.property.2 0
  norm_num at h
  linarith [abs_nonneg (a.val 0), write_scale_positive]

local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem rows_zero : flatRows (axis : Fin 2 → Direction 2) axis (ContinuousLinearMap.id ℝ V) 0 = 0 := map_zero _

theorem rows_nonzero :
    flatRows (axis : Fin 2 → Direction 2) axis (ContinuousLinearMap.id ℝ V) (fun _ => 1) ≠ 0 := by
  intro h
  have he := congrArg (fun v : PiLp 2 (fun _ : Fin 2 => V) => v 0 0) h
  norm_num [flatRows,axis,Fin.sum_univ_two,EuclideanSpace.single,PiLp.single_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at he

theorem flat_failure_negative_tolerance : ((axis : Fin 2 → Direction 2),axis) ∈ flatFailure 2 2 2 1 (-1) 0 := by
  refine .inr ⟨0, by simp, 0, by simp, ⟨0, by simp⟩, ?_⟩
  exact lt_of_lt_of_le (by norm_num) (norm_nonneg _)

theorem flat_no_failure : ((axis : Fin 2 → Direction 2),axis) ∉ flatFailure 2 2 2 (-1) 1 1 := by
  have h (a : FlatCoefficients 2 (-1)) : False := by
    have ha := a.property.2 0
    exact (lt_of_le_of_lt ha (by exact div_neg_of_neg_of_pos (by norm_num) (by positivity))).not_ge (abs_nonneg _)
  rintro (⟨a,_⟩ | ⟨_,_,_,_,a,_⟩) <;> exact h a

theorem writes_empty : writesOn ∅ (basisPairs : Sample 2 2 2) = 0 := by simp [writesOn]

theorem writes_single : writesOn {0} (basisPairs : Sample 2 2 2) ≠ 0 := by
  have h := writes_diagonal (I := {0}) (i := 0) (by simp) basisPairs
  intro e
  rw [e] at h
  simp [writesOn] at h

theorem retained_start : retainedSum {0} 0 (basisPairs : Sample 2 2 2) = 0 := by simp [retainedSum]

theorem retained_one : retainedSum {0} 1 (basisPairs : Sample 2 2 2) ≠ 0 := by
  simpa [retainedSum,writesOn,Finset.sum_filter] using writes_single

theorem cutoff_start : cutSum {0} 0 (basisPairs : Sample 2 2 2) = 0 := by simp [cutSum,retained_start]

theorem cutoff_one : cutSum {0} 1 (basisPairs : Sample 2 2 2) ≠ 0 := by
  simp only [cutSum]
  rw [ite_eq_left]
  · exact retained_one
  simp [retainedSum,Finset.sum_filter,transpose_vecMulVec,vecMulVec_mul_vecMulVec,unit_dot,
    trace_vecMulVec]
  norm_num

theorem cross_start : crossSum Finset.univ 0 (basisPairs : Sample 2 2 2) = 0 := by simp [crossSum]

theorem cross_repeat : crossSum Finset.univ 2 (fun _ : Fin 2 => (basisPairs : Sample 2 2 2) 0) ≠ 0 := by
  simp only [crossSum,cutSum,retainedSum,Finset.sum_filter,Fin.sum_univ_two]
  norm_num [transpose_vecMulVec,vecMulVec_mul_vecMulVec,unit_dot,trace_vecMulVec,vecMulVec_mulVec]

open scoped RealInnerProductSpace Matrix.Norms.L2Operator

theorem danger_passes :
    dangerList 1 ({0} : Finset (Fin 2)) (fun _ => ((axis 0 : Direction 2)).val) 1 1 (axis 0) = {0} := by
  simp [dangerList,mem_sphere_zero_iff_norm.mp (axis 0).property]

theorem danger_overflow :
    dangerList 0 ({0} : Finset (Fin 2)) (fun _ => ((axis 0 : Direction 2)).val) 1 1 (axis 0) ≠ {0} := by
  simp [dangerList,mem_sphere_zero_iff_norm.mp (axis 0).property]

theorem correction_empty :
    listCorrection axis (fun (_ : Fin 2) (_ : Direction 2) => ∅) axis = 0 := by
  simp [listCorrection]

theorem correction_changes :
    listCorrection axis (fun (_ : Fin 1) (_ : Direction 2) => {0}) (fun _ => axis 0) ≠
    listCorrection axis (fun (_ : Fin 1) (_ : Direction 2) => {0}) (fun _ => axis 1) := by
  intro h
  simp only [listCorrection,Finset.sum_singleton,Fin.sum_univ_one,sub_left_inj] at h
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  norm_num [axis,vecMulVec_apply,EuclideanSpace.single,PiLp.single_apply] at he

theorem repair_empty (x : Sample 2 2 1) :
    repairBatch ∅ (fun _ => ∅) 0 0 (fun _ => 0) 1 x = 0 := by
  simp [repairBatch,listCorrection]

theorem repair_changes :
    repairBatch Finset.univ (fun i => {i.val}) 0 0 (fun _ => 0) 1
      ((fun _ : Fin 1 => (axis 0,axis 0)) : Sample 2 2 1) ≠
    repairBatch Finset.univ (fun i => {i.val}) 0 0 (fun _ => 0) 1
      (fun _ : Fin 1 => (axis 0,axis 1)) := by
  intro h
  simp [repairBatch,listCorrection,dangerList] at h
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  norm_num [axis,vecMulVec_apply,EuclideanSpace.single,PiLp.single_apply] at he

theorem initial_empty (x : Sample 2 2 1) :
    initialCorrection ∅ (fun _ => (0 : Fin 1)) 0 0 0 1 x = 0 := by
  unfold initialCorrection
  have hz (I : Finset (Fin 1)) (hi : I = ∅) (E : I → Finset (Fin 1))
      (S : Sample 2 2 1 → Matrix (Fin 2) (Fin 2) ℝ) :
      repairBatch I E 0 0 S 1 x = 0 := by
    subst I
    simp [repairBatch,listCorrection]
  simp only [Fin.sum_univ_one]
  rw [hz _ (Finset.filter_empty _),hz _ (Finset.filter_empty _),sub_self]

theorem initial_changes :
    initialCorrection Finset.univ (fun _ => (0 : Fin 1)) 0 1 0 1
      ((fun _ : Fin 1 => (axis 0,axis 0)) : Sample 2 2 1) ≠
    initialCorrection Finset.univ (fun _ => (0 : Fin 1)) 0 1 0 1
      (fun _ : Fin 1 => (axis 0,axis 1)) := by
  have hj : (Finset.univ : Finset (Fin 1)).filter (fun _ => (0:Fin 1) = 0) = Finset.univ :=
    by ext; simp
  have hf : (Finset.univ : Finset (Fin 1)).filter
      (fun _ => (0:Fin 1) ∉ ({0,0} : Finset (Fin 1))) = ∅ := by ext; simp
  have he : (fun i : (Finset.univ : Finset (Fin 1)) => Finset.univ.erase i.val) =
      (fun _ => ∅) := by
    funext i
    ext j
    simp [Subsingleton.elim j i.val]
  have hw : (writesOn (r := 2) (d := 2) (m := 1) ∅) = fun _ => 0 := by
    funext x
    simp [writesOn]
  have hz (x : Sample 2 2 1) :
      repairBatch Finset.univ (fun _ => ∅) 0 1 (fun _ => 0) 1 x = 0 := by
    simp [repairBatch,listCorrection,dangerList]
  unfold initialCorrection
  simp only [Fin.sum_univ_one,hf,hw,neg_zero]
  have aux (I : Finset (Fin 1)) (hi : I = Finset.univ) (x : Sample 2 2 1) :
      (2:ℝ) • repairBatch I (fun i => ((Finset.univ : Finset (Fin 1)).filter fun _ => True).erase i.val) 0 1 (fun _ => 0) 1 x -
        (2:ℝ) • repairBatch I (fun i => {i.val}) 0 0 (fun _ => 0) 1 x =
        -(2:ℝ) • repairBatch Finset.univ (fun i => {i.val}) 0 0 (fun _ => 0) 1 x := by
    subst I
    rw [Finset.filter_true,he,hz,smul_zero,zero_sub,neg_smul]
  rw [aux _ hj,aux _ hj]
  exact fun h => repair_changes (smul_right_injective _ (by norm_num : -(2:ℝ) ≠ 0) h)

theorem batch_zero :
    BatchBounds ((fun _ : Fin 1 => (axis 0,axis 0)) : Sample 2 2 1) ∅ ∅ (fun _ => ∅)
      0 0 0 0 0 1 1 1 1 1 := by
  simp [BatchBounds]

theorem batch_strict :
    ¬ BatchBounds ((fun _ : Fin 1 => (axis 0,axis 0)) : Sample 2 2 1) ∅ ∅ (fun _ => ∅)
      0 0 0 0 0 0 1 1 1 1 := by
  simp [BatchBounds]

theorem advance_empty : advance (constantGate 0 1) [] (basisPairs : Sample 2 2 2) 0 = 0 := rfl

theorem advance_nonzero : advance (constantGate 0 1) (List.finRange 2) (basisPairs : Sample 2 2 2) 0 ≠ 0 :=
  memory_nonzero

theorem cut_zero : repairCut 0 ((0:ℝ) • memory (constantGate 0 1) basisPairs) = 0 := by
  simp [repairCut]

theorem cut_positive : repairCut 2 (memory (constantGate 0 1) basisPairs) ≠ 0 := by
  rw [memory_basis,cut_small]
  · exact one_ne_zero
  · norm_num [Real.sqrt_le_iff]

theorem erase_empty : eraseCorrection ∅ ∅ 1 0 0 1 1 (basisPairs : Sample 2 2 2) = 0 := by
  simp [eraseCorrection]

theorem erase_single : eraseCorrection {0} {0} 1 0 0 1 1 (basisPairs : Sample 2 2 2) ≠ 0 := by
  intro h
  have he := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 0) h
  simp [eraseCorrection,basisPairs,dangerList,Finset.sum_filter] at he
  norm_num [axis,vecMulVec_apply,EuclideanSpace.single,PiLp.single_apply] at he

open Real
open scoped Matrix.Norms.L2Operator

theorem stage_empty (X₁ : Sample 1 1 1) : StageBounds X₁ ∅ ∅ 0 0 0 0 0 0 := by
  constructor <;> norm_num

theorem stage_excess (X₁ : Sample 1 1 1) : ¬ StageBounds X₁ ∅ ∅ ((3:ℝ) • 1) 0 0 0 0 0 := by
  intro h
  have ha := h.op
  norm_num [norm_smul] at ha

theorem tests_unit (X₁ : Sample 1 1 1) : StageTests X₁ ∅ ∅ 1 0 0 0 0 0 := by
  constructor <;> norm_num [trace]

theorem tests_zero (X₁ : Sample 1 1 1) : ¬ StageTests X₁ ∅ ∅ 0 0 0 0 0 0 := by
  intro h
  have ha := h.low
  norm_num at ha

theorem change_zero (X₁ : Sample 1 1 1) : BatchChange X₁ ∅ ∅ 0 0 0 0 0 0 0 := by
  constructor <;> norm_num

theorem change_excess (X₁ : Sample 1 1 1) : ¬ BatchChange X₁ ∅ ∅ 0 ((2:ℝ) • 1) 0 0 0 0 0 := by
  intro h
  have ha := h.op
  norm_num [norm_smul] at ha

theorem projected_empty (X₁ : Sample 1 1 1) : ProjectedTests 0 X₁ ∅ 0 0 0 := by
  simp [ProjectedTests]

theorem projected_small (X₁ : Sample 1 1 1) :
    ¬ ProjectedTests ((1/2:ℝ) • 1) X₁ {0} 0 0 (2*log (1/2)) := by
  intro h
  have hn (i : Fin 1) : ‖(X₁ i).2.val‖ = 1 := mem_sphere_zero_iff_norm.mp (X₁ i).2.property
  have hk (i : Fin 1) : ‖(X₁ i).1.val‖ = 1 := mem_sphere_zero_iff_norm.mp (X₁ i).1.property
  have htest : StageTests X₁ ∅ {0} ((1/2:ℝ) • 1) 0 (2*log (1/2)) 0 (1/2) 0 := by
    constructor <;> norm_num [trace,smul_mul_assoc,mul_smul_comm,norm_smul,hn,hk,
      show 2*log (1/2)/2 = log (1/2) by ring,exp_log (by norm_num : (0:ℝ) < 1/2),
      show √(4:ℝ) = 2 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]
    all_goals try exact (abs_real_inner_le_norm _ _).trans (by norm_num [hn,hk,norm_smul])
  have hb := (h le_rfl (fun i j hij => (hij (Subsingleton.elim i j)).elim)
    ∅ {0} 0 (1/2) (by norm_num) (by simp) htest).1 0 (by simp)
  norm_num [norm_smul,hn] at hb

theorem extension_empty (X₁ : Sample 1 1 1) :
    ExtensionTests ∅ ∅ ∅ 0 0 0 0 0 0 0 (fun _ _ => True) X₁ := by
  refine ⟨projected_empty X₁,?_⟩
  intro n w ρ _ _ _ _ ht
  have h := ht.low
  norm_num at h

theorem extension_small (X₁ : Sample 1 1 1) :
    ¬ ExtensionTests ∅ ∅ {0} 0 (fun _ => (1/2:ℝ) • 1) 0 (2*log (1/2)) 0 0 0
      (fun _ _ => True) X₁ :=
  fun h => projected_small X₁ h.1

theorem initial_tests_empty (X₁ : Sample 1 1 1) : InitialTests ∅ 0 0 X₁ 0 := by norm_num [InitialTests]

theorem initial_tests_excess (X₁ : Sample 1 1 1) : ¬ InitialTests ∅ (fun _ => (3:ℝ) • 1) 0 X₁ 0 := by
  intro h
  have h₀ := h.1
  norm_num [norm_smul] at h₀

theorem later_tests_unit (X₁ : Sample 1 1 1) : LaterTests ∅ ∅ (fun _ => 1) 0 0 0 0 0 X₁ 0 := by
  exact ⟨⟨∅,0,tests_unit X₁⟩,projected_empty X₁,by funext i j; simp⟩

theorem later_tests_zero (X₁ : Sample 1 1 1) : ¬ LaterTests ∅ ∅ 0 0 0 0 0 0 X₁ 0 := by
  rintro ⟨⟨P,w,h⟩,_⟩
  have h₀ := h.low
  norm_num at h₀

end CausalEraseGatesRaiseLinearAttentionRecall.Sanity
