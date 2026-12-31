/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.StageNext
public import CausalEraseGatesRaiseLinearAttentionRecall.WriteResult
public import CausalEraseGatesRaiseLinearAttentionRecall.Recursion

/-!
# Converting write batch estimates into the induction step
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

set_option maxHeartbeats 800000 in
/-- Turn the simultaneous write estimate into the common update bounds,
with the correction already tested on old and fresh queries. -/
theorem write_change [NeZero d]
    (hu : 1 ≤ u) (hd : 10000000*u ≤ log d) (hr : 10000000*u ≤ log r)
    (he : L = log r+log d) (hs : 0 < s) (hs' : log s ≤ u)
    (ht : 0 < J.card) (ht' : log J.card ≤ L) (ht₀ : 5000000*u ≤ log J.card)
    {R Γ : ℝ} (hR : 0 < R) (hR' : log R ≤ log d/2-30000*u)
    (hΓ : Γ ≤ exp (L/2-250000*u))
    (h : StageBounds x I P M w L u δ n)
    (hc : ∀ i j, i ≠ j → |⟪K x i,K x j⟫_ℝ| ≤ √(s/d))
    {G : Matrix (Fin r) (Fin d) ℝ} {ρ : Fin m → Fin m → ℝ}
    (hρ : ∀ i j, |ρ i j| ≤ 2)
    (hgo : ‖G‖ ≤ exp (max (log d) (log r)/2-100000*u))
    (hgr : ∀ i ∈ P ∪ J, ‖B G x i‖ ≤ exp (log d/2-100000*u))
    (hgc : ∀ i ∈ P ∪ J, ‖A G x i‖ ≤ exp (log r/2-15000*u))
    (hgs : ∀ i ∈ P ∪ J, ∀ j ∈ P ∪ J, |Y G x i j-ρ i j| ≤ exp (-15000*u))
    (hv : ∀ i ∉ J, v i = 0) (hv' : ∀ i ∈ J, v i ∈ Set.Icc 4 R)
    (hf : √(F N) ≤ exp (L/2-20000*u)*s + Γ)
    (ho : ‖N‖ ≤ exp (max (log d) (log r)/2-20000*u)*s +
      J.card * (exp (-2000*L)*exp (3*L)) + ‖G‖)
    (hcol : ∀ i, ‖A N x i - v i • V x i‖ ≤ exp (log r/2-20000*u)*s + ‖A G x i‖)
    (hrow : ∀ j, ‖B N x j‖ ≤ exp (log d/2-20000*u)*s + ‖B G x j‖ + R)
    (hscore : ∀ i j, (∀ k, i ≠ k → |⟪K x i,K x k⟫_ℝ| ≤ √(s/d)) → ∀ b : ℝ,
        |Y N x i j - v i*⟪V x j,V x i⟫_ℝ + b| ≤ exp (-20000*u)*s + R*√(s/d) +
          |Y G x i j - b| + 2/(J.card:ℝ)*|b|) :
    BatchChange x P J M (M+N) w v ρ L u := by
  have hd₀ := NeZero.pos d
  have ha : log (√(s/d)) ≤ u-log d/2 := by
    rw [log_sqrt (by positivity),log_div (by positivity) (by positivity)]
    linarith
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := write_result_budget hu hd hr he hs hs'
    (by positivity) ht' ht₀ (by positivity) ha hR hR'
  refine ⟨hv,fun i hi => ⟨(hv' i hi).1,(hv' i hi).2.trans
    ((log_le_iff_le_exp hR).mp hR')⟩,?_,?_,?_,?_,?_⟩
  · rw [add_sub_cancel_left]
    exact hf.trans ((add_le_add_right hΓ _).trans h₁)
  · exact (norm_add_le M N).trans (add_le_add_right (ho.trans
      ((add_le_add_right hgo _).trans h₂)) _)
  · intro i hi
    simp only [map_add,LinearMap.add_apply,add_sub_cancel_left]
    exact (hcol i).trans ((add_le_add_right (hgc i hi) _).trans h₃)
  · intro i hi
    simp only [transpose_add,map_add,LinearMap.add_apply]
    exact (norm_add_le _ _).trans (add_le_add_right ((hrow i).trans
      ((add_le_add_left (add_le_add_right (hgr i hi) _) _).trans h₄)) _)
  · intro i hi j hj
    simp only [map_add,LinearMap.add_apply,inner_add_right]
    refine (write_recursion (by positivity) (hρ i j) (hgs i hi j hj)
      h₅ (hscore i j (hc i) (ρ i j))).trans ?_
    exact (exp_le_exp.mpr (by linarith : -10000*u ≤ -500*u)).trans
      (le_mul_of_one_le_right (exp_pos _).le (by split <;> linarith [(stage_weight h i).1]))

end CausalEraseGatesRaiseLinearAttentionRecall
