/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.VectorConcentration

/-!
# Independent sums on a finite product
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
variable {ι α E : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  (μ : Measure α) [IsProbabilityMeasure μ]

/-- Specialization to a finite collection of independent vector writes.
The bound uses the raw second moments and permits exceptional large writes. -/
theorem independent_concentration {Y : ι → α → E} (hm : ∀ i, Measurable (Y i))
    (hi : ∀ i, Integrable (Y i) μ) (hj : ∀ i, Integrable (fun t => ‖Y i t‖^2) μ)
    {a p : ℝ} (ha : 0 < a) (hp : 0 ≤ p)
    (hb : (∑ i, ∫ t, ‖Y i t‖^2 ∂μ) ≤ (a/4)^2)
    (ht : ∀ i, μ.real {t | a/4 < ‖Y i t‖} ≤ p) (s : ℝ) :
    (Measure.pi fun _ : ι => μ).real {x | a*s ≤ ‖∑ i, (Y i (x i) - ∫ z, Y i z ∂μ)‖} ≤
      (exp (1-s) + Fintype.card ι*p) * exp (5/16) := by
  let T := Fintype.card ι
  let e : ι ≃ Fin T := Fintype.equivFin ι
  let I (n : ℕ) := Finset.univ.filter fun i => (e i).val < n
  let Z (i : ι) (x : ι → α) := Y i (x i) - ∫ z, Y i z ∂μ
  let S (n : ℕ) (x : ι → α) := ∑ i ∈ I n, Z i x
  let v (n : ℕ) := if h : n < T then ∫ z, ‖Y (e.symm ⟨n,h⟩) z‖^2 ∂μ else 0
  have hI : I T = Finset.univ := by ext i; simp [I]
  have hS (n) (_ : n ≤ T) : Measurable (S n) := by
    exact Finset.measurable_fun_sum _ (fun i _ =>
      ((hm i).comp (measurable_pi_apply i)).sub measurable_const)
  have h0 (x) : S 0 x = 0 := by simp [S,I]
  have hv (n) (hn : n < T) : 0 ≤ v n := by
    dsimp only [v]
    rw [dite_eq_left hn]
    exact integral_nonneg fun _ => sq_nonneg _
  have hu : ∑ n ∈ Finset.range T, v n ≤ (a/4)^2 := by
    refine le_trans (le_of_eq ?_) hb
    symm
    apply Finset.sum_bij (fun i _ => (e i).val)
    · intro i _
      exact Finset.mem_range.mpr (e i).isLt
    · intro i _ j _ h
      exact e.injective (Fin.ext h)
    · intro n hn
      exact ⟨e.symm ⟨n,Finset.mem_range.mp hn⟩,Finset.mem_univ _,by simp⟩
    · intro i _
      simp [v,(e i).isLt]
  have h := vector_concentration μ S T hS h0 v hv ha hp hu
  suffices hfin : (Measure.pi fun _ : ι => μ).real {x | a*s ≤ ‖S T x‖} ≤
      (exp (1-s) + T*p) * exp (5/16) by
    simpa only [S,hI,Z,T] using hfin
  refine h ?_ s
  intro n hn
  let i := e.symm ⟨n,hn⟩
  have hei : (e i).val = n := by simp [i]
  refine ⟨i, fun x => ⟨Y i,hm i,hi i,hj i,?_,ht i,fun t => ?_⟩⟩
  · simp [v,hn,i]
  have he : I (n+1) = insert i (I n) := by
    ext j
    simp only [I,Finset.mem_insert,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [← e.injective.eq_iff,Fin.ext_iff,hei]
    omega
  have hne (j) (hj : j ∈ I n) : j ≠ i := by
    rintro rfl
    exact (ne_of_lt (Finset.mem_filter.mp hj).2) hei
  dsimp only [S]
  rw [he,Finset.sum_insert (by simp [I,hei]),add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun j hj => by simp [Z,Function.update_of_ne (hne j hj)]
  · simp [Z]
end CausalEraseGatesRaiseLinearAttentionRecall
