/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.SparseMoment

/-!
# Adaptive centered increments on an ordered subset of a product sample
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
variable {ι α E : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  (μ : Measure α) [IsProbabilityMeasure μ] {q : ℕ}

/-- Section 3.7 uses the list order for the driving coordinates. Each raw
increment may use every earlier coordinate, with a common tail estimate. -/
theorem ordered_concentration (e : Fin q → ι) (he : Function.Injective e)
    (Z : Fin q → (ι → α) → E) (hm : ∀ i, Measurable (Z i))
    (hf : ∀ i x y, (∀ j ≤ i, x (e j) = y (e j)) → Z i x = Z i y)
    {a p B u : ℝ} (ha : 0 < a) (hp : 0 ≤ p) (hu : u ≤ a/4)
    (hv : (q:ℝ)*(u^2+p*B^2) ≤ (a/4)^2)
    (hstep : ∀ i x, ∃ Y : α → E, Measurable Y ∧ (∀ t, ‖Y t‖ ≤ B) ∧
      μ.real {t | u < ‖Y t‖} ≤ p ∧
      ∀ t, Z i (Function.update x (e i) t) = Y t - ∫ z, Y z ∂μ) (s : ℝ) :
    (Measure.pi fun _ : ι => μ).real {x | a*s ≤ ‖∑ i, Z i x‖} ≤
      (exp (1-s) + q*p) * exp (5/16) := by
  let I (n : ℕ) := Finset.univ.filter fun i : Fin q => i.val < n
  let S (n : ℕ) (x : ι → α) := ∑ i ∈ I n, Z i x
  have hI : I q = Finset.univ := by ext i; simp [I]
  have hS (n) (_ : n ≤ q) : Measurable (S n) :=
    Finset.measurable_fun_sum _ (fun i _ => hm i)
  have h0 (x) : S 0 x = 0 := by simp [S,I]
  have h := vector_concentration μ S q hS h0 (fun _ => u^2+p*B^2)
    (fun _ _ => by positivity) ha hp (by simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using hv)
  suffices ht : (Measure.pi fun _ : ι => μ).real {x | a*s ≤ ‖S q x‖} ≤
      (exp (1-s) + q*p) * exp (5/16) by simpa only [S,hI] using ht
  refine h ?_ s
  intro n hn
  let i : Fin q := ⟨n,hn⟩
  refine ⟨e i, fun x => ?_⟩
  obtain ⟨Y,hY,hb,ht,heq⟩ := hstep i x
  refine ⟨Y,hY,Integrable.of_bound hY.aestronglyMeasurable B (ae_of_all _ hb),
    Integrable.of_bound (hY.norm.pow_const 2).aestronglyMeasurable (B^2)
      (ae_of_all _ fun t => by simpa using pow_le_pow_left₀ (norm_nonneg _) (hb t) 2),
    (sparse_second_moment μ hY hb (u := u)).trans ?_,
    (measureReal_mono fun t h' => hu.trans_lt h').trans ht,fun t => ?_⟩
  · exact add_le_add (mul_le_of_le_one_left (sq_nonneg _) measureReal_le_one)
      (mul_le_mul_of_nonneg_right ht (sq_nonneg _))
  have hi : I (n+1) = insert i (I n) := by
    ext j
    simp only [I,Finset.mem_insert,Finset.mem_filter,Finset.mem_univ,true_and,Fin.ext_iff,i]
    omega
  dsimp only [S]
  rw [hi,Finset.sum_insert (by simp [I,i]),add_comm,heq]
  congr 1
  refine Finset.sum_congr rfl fun j hj => hf j _ _ fun k hk => ?_
  exact Function.update_of_ne (he.ne (ne_of_lt
    (lt_of_le_of_lt hk (show j < i from (Finset.mem_filter.mp hj).2)))) _ _
end CausalEraseGatesRaiseLinearAttentionRecall
