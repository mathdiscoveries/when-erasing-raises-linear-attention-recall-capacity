/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.StageTests

/-!
# Starting the induction with the unit-write memory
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

theorem stage_root {a b e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e)
    (h : |a-b| ≤ e^2) : |√a-√b| ≤ e := by
  have h₁ := sq_sqrt ha
  have h₂ := sq_sqrt hb
  have h₃ := sqrt_nonneg a
  have h₄ := sqrt_nonneg b
  rcases le_total (√a) (√b) with hh | hh
  · rw [abs_of_nonpos (sub_nonpos.mpr hh)]
    nlinarith [(abs_le.mp h).1,mul_nonneg h₃ (sub_nonneg.mpr hh)]
  · rw [abs_of_nonneg (sub_nonneg.mpr hh)]
    nlinarith [(abs_le.mp h).2,mul_nonneg h₄ (sub_nonneg.mpr hh)]

theorem stage_initial (hu : 1 ≤ u) (hδ : 0 ≤ δ)
    (ha : |(I.card:ℝ)-m| ≤ exp (L-62500*u))
    (ho : ‖writesOn I x‖ ≤ exp (max (log d) (log r)/2+6*u))
    (hf : |F (writesOn I x) - (I.card:ℝ)| ≤ exp (L-2000000*u))
    (himg : ∀ i ∈ I, ‖A (writesOn I x) x i‖ ≤ √((m:ℝ)/d)+exp (log r/2-1000*u) ∧
        ‖B (writesOn I x) x i‖ ≤ √((m:ℝ)/r)+exp (log d/2-1000*u))
    {S : Fin m → Fin m → ℝ}
    (hsc : ∀ i ∈ I, ∀ j ∈ I, |S i j| ≤ 1.5 ∧
        |V x j ⬝ᵥ (writesOn I x *ᵥ K x i) -
          ((if i = j then 1 else 0) + S i j)| ≤ exp (-20000*u)) :
    StageBounds x I I (writesOn I x) 0 L u δ 0 := by
  have hm : (m:ℝ) ≤ (1+δ/200)*m := le_mul_of_one_le_left (by positivity) (by linarith)
  refine ⟨fun _ _ => rfl,fun _ hi he => (he hi).elim,?_,by simpa using ho,?_,?_,
    fun _ _ => by simp,?_⟩
  · simp only [Nat.cast_zero,zero_add,one_mul]
    have hn : 0 ≤ F (writesOn I x) := by
      simp only [trace,diag_apply,mul_apply,transpose_apply,← sq]
      positivity
    apply stage_root hn (by positivity) (by positivity)
    refine (abs_sub_le _ (I.card:ℝ) _).trans ((add_le_add hf ha).trans ?_)
    rw [sq,← exp_add]
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    apply log_pair_budget (by positivity) (by positivity) <;> simp only [log_exp] <;> linarith
  · intro i hi
    simp only [Pi.zero_apply,zero_smul,sub_zero,Nat.cast_zero,zero_add,one_mul]
    exact (himg i hi).1.trans (add_le_add_left (sqrt_le_sqrt
      (div_le_div_of_nonneg_right hm (by positivity))) _)
  · intro i hi
    simp only [Nat.cast_zero,zero_add,one_mul]
    exact (himg i hi).2.trans (add_le_add_left (sqrt_le_sqrt
      (div_le_div_of_nonneg_right hm (by positivity))) _)
  · intro _ i hi j hj
    obtain ⟨h₁,h₂⟩ := hsc i hi j hj
    rw [score_inner,real_inner_comm] at h₂
    have h₃ : exp (-20000*u) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    simp only [Pi.zero_apply,ite_self,Nat.cast_zero,zero_add,add_zero,mul_one]
    apply abs_le.mpr
    split at h₂ <;> constructor <;> linarith [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
      (abs_le.mp h₂).1,(abs_le.mp h₂).2]

end CausalEraseGatesRaiseLinearAttentionRecall
