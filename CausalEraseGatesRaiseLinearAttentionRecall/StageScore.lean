/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.StageInitial
public import CausalEraseGatesRaiseLinearAttentionRecall.GateVector

/-!
# Uniform score envelopes for the erase regime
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

theorem stage_cross [NeZero r] (hu : 1 ≤ u) (hs : 0 < s) (hs' : log s ≤ u)
    (hdr : log d ≤ log r) {b t : ℝ}
    (hb : 0 ≤ b) (hb' : b ≤ exp (log d/2-30000*u)) (ht : |t| ≤ √(s/r)) :
    |b| * |t| ≤ 1 := by
  have hr := NeZero.pos r
  rw [abs_of_nonneg hb]
  refine (mul_le_mul hb' ht (abs_nonneg _) (exp_pos _).le).trans ?_
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_exp,log_sqrt (by positivity),
    log_div (by positivity) (by positivity),log_one]
  linarith

theorem stage_scalar {a b p q z t y : ℝ} (hu : 1 ≤ u) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 1 ≤ p) (hq : |q| ≤ p*(1+a)) (hz : |z| ≤ 2) (ht : |t| ≤ 1+b)
    (hy : |y-t-(q-z)| ≤ exp (-500*u)*(1+a)) :
    |y| ≤ (p+10)*(1+(a+b)) := by
  have hh := hy.trans (mul_le_of_le_one_left (by linarith)
    (exp_le_one_iff.mpr (by linarith)))
  rw [show y = y-t-(q-z)+(q-z)+t by ring]
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add hh ((abs_sub _ _).trans (add_le_add hq hz)))) ht).trans ?_)
  nlinarith

variable {ρ : Fin m → Fin m → ℝ}

theorem stage_pre [NeZero r] (hu : 1 ≤ u) (hs : 0 < s) (hs' : log s ≤ u)
    (hdr : log d ≤ log r) (h : StageBounds x I P M w L u δ n)
    (ht : StageTests x I P M w L u δ s)
    (hc : ∀ i j, i ≠ j → |⟪V x i,V x j⟫_ℝ| ≤ √(s/r))
    (hfr : ∀ i j,
        (i ∈ J → (j ∈ J ∨ ‖B M x j‖^2 ≤ (1+δ/100)*m/r) → |Y M x i j| ≤ 1.5) ∧
        (i ∉ J → j ∈ J → ‖A M x i-w i • V x i‖^2 ≤ (1+δ/100)*m/d →
          |Y M x i j| ≤ 1.5 + |w i| * |⟪V x j,V x i⟫_ℝ|))
    (i : Fin m) (hi : i ∈ P ∪ J) (j : Fin m) (hj : j ∈ P ∪ J) (hn : i ∈ J ∨ j ∈ J) :
    |Y M x i j| ≤ 2.5 := by
  by_cases hij : i ∈ J
  · exact ((hfr i j).1 hij (by
      rcases Finset.mem_union.mp hj with h₁|h₁
      · exact Or.inr (ht.row j h₁)
      · exact Or.inl h₁)).trans (by norm_num)
  have hi' := (Finset.mem_union.mp hi).resolve_right hij
  have hj' := hn.resolve_left hij
  have hne : j ≠ i := fun he => hij (he ▸ hj')
  exact ((hfr i j).2 hij hj' (ht.col i hi')).trans (by
    linarith [stage_cross hu hs hs' hdr (stage_weight h i).1 (stage_weight h i).2 (hc j i hne)])

theorem batch_weight (h : BatchChange x P J M N w v ρ L u) (i : Fin m) :
    0 ≤ v i ∧ v i ≤ exp (log d/2-30000*u) := by
  by_cases hi : i ∈ J
  · exact ⟨le_trans (by norm_num) (h.range i hi).1,(h.range i hi).2⟩
  rw [h.zero i hi]
  exact ⟨le_rfl,(exp_pos _).le⟩

theorem stage_scores [NeZero r] (hu : 1 ≤ u) (hs : 0 < s) (hs' : log s ≤ u)
    (h : StageBounds x I P M w L u δ n) (ht : StageTests x I P M w L u δ s)
    (hc : ∀ i j, i ≠ j → |⟪V x i,V x j⟫_ℝ| ≤ √(s/r))
    (hfr : ∀ i j,
        (i ∈ J → (j ∈ J ∨ ‖B M x j‖^2 ≤ (1+δ/100)*m/r) → |Y M x i j| ≤ 1.5) ∧
        (i ∉ J → j ∈ J → ‖A M x i-w i • V x i‖^2 ≤ (1+δ/100)*m/d →
          |Y M x i j| ≤ 1.5 + |w i| * |⟪V x j,V x i⟫_ℝ|))
    (hb : BatchChange x P J M N w v ρ L u) (hρ : ∀ i j, |ρ i j| ≤ 2)
    (hdr : log d ≤ log r) (i : Fin m) (hi : i ∈ P ∪ J) (j : Fin m) (hj : j ∈ P ∪ J) :
    |Y N x i j| ≤ 10*(((n+1:ℕ):ℝ)+1)*(1+if i = j then (w+v) i else 0) := by
  have ha := stage_weight h i
  have hv := batch_weight hb i
  have hw : 0 ≤ (if i = j then w i else 0) := by split <;> linarith [ha.1]
  have hv' : 0 ≤ (if i = j then v i else 0) := by split <;> linarith [hv.1]
  have hq : |Y M x i j| ≤ 10*((n:ℝ)+1)*(1+if i = j then w i else 0) := by
    by_cases hn : i ∈ J ∨ j ∈ J
    · exact (stage_pre hu hs hs' hdr h ht hc hfr i hi j hj hn).trans
        (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    push Not at hn
    exact h.scores hdr i ((Finset.mem_union.mp hi).resolve_right hn.1)
      j ((Finset.mem_union.mp hj).resolve_right hn.2)
  have hit : |v i*⟪V x j,V x i⟫_ℝ| ≤ 1+(if i = j then v i else 0) := by
    rw [abs_mul]
    split
    · rw [abs_of_nonneg hv.1]
      exact (mul_le_of_le_one_right hv.1 (unit_overlap (x j).2 (x i).2)).trans (by linarith)
    · next hne =>
      rw [add_zero]
      exact stage_cross hu hs hs' hdr hv.1 hv.2 (hc j i (Ne.symm hne))
  refine (stage_scalar hu hw hv' (by linarith [Nat.cast_nonneg (α := ℝ) n]) hq
    (hρ i j) hit (hb.score i hi j hj)).trans_eq ?_
  rw [Pi.add_apply,Nat.cast_add,Nat.cast_one]
  split <;> ring

end CausalEraseGatesRaiseLinearAttentionRecall
