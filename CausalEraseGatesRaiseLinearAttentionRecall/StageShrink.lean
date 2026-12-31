/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.StageNext
public import CausalEraseGatesRaiseLinearAttentionRecall.EraseResult
public import CausalEraseGatesRaiseLinearAttentionRecall.IdealGate
public import CausalEraseGatesRaiseLinearAttentionRecall.Recursion

/-!
# Allowance for the deterministic contraction on old scores
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d m : ℕ}
local notation "K" => (fun (x : Sample r d m) i => Subtype.val (Prod.fst (x i)))
local notation "V" => (fun (x : Sample r d m) i => Subtype.val (Prod.snd (x i)))
local notation "A" => (fun (M : Matrix (Fin r) (Fin d) ℝ) (x : Sample r d m) i =>
  Matrix.toEuclideanLin M (K x i))
local notation "B" => (fun (M : Matrix (Fin r) (Fin d) ℝ) (x : Sample r d m) i =>
  Matrix.toEuclideanLin (Matrix.transpose M) (V x i))
local notation "F" => (fun (M : Matrix (Fin r) (Fin d) ℝ) => Matrix.trace (Matrix.transpose M*M))
local notation "Y" => (fun (M : Matrix (Fin r) (Fin d) ℝ) (x : Sample r d m) i j =>
  inner ℝ (V x j) (A M x i))

variable {x : Sample r d m} {I P J : Finset (Fin m)}
  {M N : Matrix (Fin r) (Fin d) ℝ} {w v : Fin m → ℝ}
  {L u δ s : ℝ} {n : ℕ}

theorem stage_transpose_limit [NeZero r] (hu : 1 ≤ u) (he : L = log r+log d)
    (hm : 0 < m) (hm' : log m ≤ L) (hδ : δ ∈ Set.Ioc (0:ℝ) (1/2))
    (ht : StageTests x I P M w L u δ s)
    (hnew : ∀ j ∈ J, ‖B M x j‖^2 ≤ (1+δ/200)*m/r)
    (j : Fin m) (hj : j ∈ P ∪ J) : ‖B M x j‖ ≤ exp (log d/2+u) := by
  have hr := NeZero.pos r
  have h₁ : ‖B M x j‖^2 ≤ 2*(m:ℝ)/r := by
    rcases Finset.mem_union.mp hj with hp | hj'
    · exact (ht.row j hp).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith [hδ.2]) (by positivity)) (by positivity))
    · exact (hnew j hj').trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith [hδ.2]) (by positivity)) (by positivity))
  refine (le_sqrt_of_sq_le h₁).trans ?_
  apply (log_le_iff_le_exp (by positivity)).mp
  rw [log_sqrt (by positivity),log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem stage_pre_score [NeZero r] (hu : 1 ≤ u) (hs : 0 < s) (hs' : log s ≤ u)
    (hdr : log d ≤ log r) (h : StageBounds x I P M w L u δ n)
    (ht : StageTests x I P M w L u δ s)
    (hc : ∀ i j, i ≠ j → |⟪V x i,V x j⟫_ℝ| ≤ √(s/r))
    (hfr : ∀ i j,
        (i ∈ J → (j ∈ J ∨ ‖B M x j‖^2 ≤ (1+δ/100)*m/r) → |Y M x i j| ≤ 1.5) ∧
        (i ∉ J → j ∈ J → ‖A M x i-w i • V x i‖^2 ≤ (1+δ/100)*m/d →
          |Y M x i j| ≤ 1.5 + |w i| * |⟪V x j,V x i⟫_ℝ|))
    (i : Fin m) (hi : i ∈ P ∪ J) (j : Fin m) (hj : j ∈ P ∪ J) :
    |Y M x i j| ≤ exp (5*u)*(1+if i = j then w i else 0) := by
  by_cases hn : i ∈ J ∨ j ∈ J
  · refine (stage_pre hu hs hs' hdr h ht hc hfr i hi j hj hn).trans ?_
    exact le_trans (by linarith [add_one_le_exp (5*u)] : (2.5:ℝ) ≤ exp (5*u))
      (le_mul_of_one_le_right (exp_pos _).le (by split <;> linarith [(stage_weight h i).1]))
  push Not at hn
  have hip := (Finset.mem_union.mp hi).resolve_right hn.1
  have hjp := (Finset.mem_union.mp hj).resolve_right hn.2
  split
  · next hij => subst j; exact ht.diag hdr i hip
  · next hij => rw [add_zero,mul_one]; exact ht.off hdr i hip j hjp (Or.inl hij)

theorem stage_shrink_budget {a h : ℝ} (hu : 1 ≤ u) (ha : 0 ≤ a)
    (hh : h ≤ exp (-13000000*u)) :
    exp (-10000*u)+exp (-15000*u)+h*((exp (5*u)+2)*(1+a)) ≤ exp (-500*u)*(1+a) := by
  have hb : exp (-10000*u)+exp (-15000*u)+exp (-13000000*u)*(exp (5*u)+2) ≤
      exp (-500*u) := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    apply log_pair_budget (by positivity) (by positivity)
    · apply log_pair_budget (by positivity) (by positivity) <;> simp only [log_exp] <;> linarith
    · rw [log_mul (by positivity) (by positivity),log_exp,log_exp]
      rw [← le_sub_iff_add_le']
      apply log_pair_budget (by positivity) (by positivity)
      · rw [log_exp]; linarith
      · linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  rw [← mul_assoc h]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (by linarith : 0 ≤ 1+a))
  rw [add_mul]
  exact add_le_add (le_mul_of_one_le_right (by positivity) (by linarith))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by positivity)) (by positivity))

end CausalEraseGatesRaiseLinearAttentionRecall
