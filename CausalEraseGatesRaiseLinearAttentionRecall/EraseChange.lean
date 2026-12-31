/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.StageShrink

/-!
# Converting the erase estimates into the induction step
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

theorem erase_stage_score [NeZero d] {T : ℕ} {β : ℝ} (hu : 1 ≤ u)
    (hβ : β ∈ Set.Icc (0:ℝ) 1) (hβ' : β*T/d ≤ exp (-13000000*u))
    (i j : Fin m) (hw : 0 ≤ w i)
    {ρ b : ℝ} (hρ : |ρ| ≤ 2) (hf : i ∈ J → ρ = 0)
    (hp : |Y M x i j| ≤ exp (5*u)*(1+if i = j then w i else 0))
    (hg : |b-ρ| ≤ exp (-15000*u))
    (hy : |Y N x i j - 4*⟪V x j,(if i ∈ J then V x i else 0)⟫_ℝ -
      (if i ∈ J then Y M x i j else (1-β/d)^T*(Y M x i j - b))| ≤ exp (-10000*u)) :
    |Y N x i j - (if i ∈ J then 4 else 0)*⟪V x j,V x i⟫_ℝ - (Y M x i j - ρ)| ≤
      exp (-500*u)*(1+if i = j then w i else 0) := by
  have ha : 0 ≤ (if i = j then w i else 0) := by split <;> linarith
  by_cases hi : i ∈ J
  · rw [ite_eq_left hi,hf hi,sub_zero]
    rw [ite_eq_left hi,ite_eq_left hi] at hy
    exact hy.trans ((exp_le_exp.mpr (by linarith : -10000*u ≤ -500*u)).trans
      (le_mul_of_one_le_right (exp_pos _).le (by linarith)))
  rw [ite_eq_right hi,inner_zero_right,ite_eq_right hi] at hy
  conv_lhs => rw [ite_eq_right hi,zero_mul,← mul_zero (4:ℝ)]
  have hq : (1-β/d)^T ∈ Set.Icc (1-β*T/d) 1 := ideal_shrinkage hβ (le_refl T)
  have hq' : 0 ≤ (1-β/d)^T :=
    le_trans (sub_nonneg.mpr (hβ'.trans (exp_le_one_iff.mpr (by linarith)))) hq.1
  refine shrink_recursion hq hq' ?_ hg (stage_shrink_budget hu ha hβ') hy
  refine (abs_sub _ _).trans ((add_le_add hp hρ).trans ?_)
  rw [add_mul]
  linarith

theorem erase_change [NeZero d] [NeZero r] {T : ℕ} {β E : ℝ}
    (hu : 1 ≤ u) (hd : 10000000*u ≤ log d) (hdr : log d ≤ log r)
    (he : L = log r+log d) (hs : 0 < s) (hs' : log s ≤ u)
    (hE : 0 < E) (hE' : log E ≤ -6000000*u)
    (hβ : β ∈ Set.Icc (0:ℝ) 1) (hβ' : β*T/d ≤ exp (-13000000*u))
    (hm : 0 < m) (hm' : log m ≤ L) (hδ : δ ∈ Set.Ioc (0:ℝ) (1/2))
    (h : StageBounds x I P M w L u δ n) (ht : StageTests x I P M w L u δ s)
    (hc : ∀ i j, i ≠ j → |⟪V x i,V x j⟫_ℝ| ≤ √(s/r))
    (hnew : ∀ j ∈ J, ‖B M x j‖^2 ≤ (1+δ/200)*m/r)
    (hfr : ∀ i j,
        (i ∈ J → (j ∈ J ∨ ‖B M x j‖^2 ≤ (1+δ/100)*m/r) → |Y M x i j| ≤ 1.5) ∧
        (i ∉ J → j ∈ J → ‖A M x i-w i • V x i‖^2 ≤ (1+δ/100)*m/d →
          |Y M x i j| ≤ 1.5 + |w i| * |⟪V x j,V x i⟫_ℝ|))
    {G : Matrix (Fin r) (Fin d) ℝ} {ρ : Fin m → Fin m → ℝ}
    (hρ : ∀ i j, |ρ i j| ≤ 2) (hz : ∀ i ∈ J, ∀ j, ρ i j = 0)
    (hgs : ∀ i ∈ P ∪ J, ∀ j ∈ P ∪ J, |Y G x i j-ρ i j| ≤ exp (-15000*u))
    (hy : ∀ i j,
      let y := if i ∈ J then V x i else 0
      let z := if i ∈ J then Y M x i j else (1-β/d)^T*(Y M x i j - Y G x i j)
      √(F (N-M)) ≤ E*√(F M) + 4*(exp (log r/2-20000*u)*s) ∧
      ‖N‖ ≤ ‖M‖ + 4*(exp (log r/2-20000*u)*s) ∧
      ‖B N x j‖ ≤ ‖B M x j‖ + 4*(exp (-20000*u)*s+2) ∧
      ‖A N x i - A M x i - (4:ℝ) • y‖ ≤
        ‖M‖*E + 4*(exp (log r/2-20000*u)*s+E) ∧
      (‖B M x j‖ ≤ exp (log d/2+u) →
        |Y N x i j - 4*⟪V x j,y⟫_ℝ - z| ≤ exp (-10000*u))) :
    BatchChange x P J M N w (fun i => if i ∈ J then 4 else 0) ρ L u := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := erase_result_budget hu hd hdr he hs hs' hE hE'
  let k : Fin m := ⟨0,hm⟩
  refine ⟨fun _ hi => ite_eq_right hi,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [ite_eq_left hi]
    exact ⟨le_rfl,by linarith [add_one_le_exp (log d/2-30000*u)]⟩
  · exact (hy k k).1.trans ((add_le_add_left
      (mul_le_mul_of_nonneg_left ht.high hE.le) _).trans h₁)
  · rw [max_eq_right hdr]
    exact (hy k k).2.1.trans (add_le_add_right h₂ _)
  · intro i _
    have ha := (hy i k).2.2.2.1
    have ho := ht.op
    rw [max_eq_right hdr] at ho
    have hb := ha.trans ((add_le_add_left (mul_le_mul_of_nonneg_right ho hE.le) _).trans h₄)
    by_cases hi : i ∈ J <;> simpa [hi] using hb
  · intro j _
    exact (hy k j).2.2.1.trans (add_le_add_right h₃ _)
  · intro i hi j hj
    exact erase_stage_score hu hβ hβ' i j (stage_weight h i).1 (hρ i j) (fun ht => hz i ht j)
      (stage_pre_score hu hs hs' hdr h ht hc hfr i hi j hj) (hgs i hi j hj)
      ((hy i j).2.2.2.2 (stage_transpose_limit hu he hm hm' hδ ht hnew j hj))

end CausalEraseGatesRaiseLinearAttentionRecall
