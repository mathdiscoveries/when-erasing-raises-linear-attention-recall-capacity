/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.StageNext
public import CausalEraseGatesRaiseLinearAttentionRecall.Trajectory

/-!
# The two local score estimates along a chronological sequence of batches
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

variable {a : Fin m → ℕ} {ρ : Fin m → Fin m → ℝ}
local notation "W" => (fun (n : ℕ) (i : Fin m) => ite (0 < a i ∧ a i ≤ n) (w i) 0)
local notation "U" => (fun (n : ℕ) (i : Fin m) => ite (a i = n+1) (w i) 0)

theorem path_weight :
    W n + U n = W (n+1) := by
  ext i
  simp only [Pi.add_apply]
  split_ifs <;> first | omega | simp_all only [add_zero,zero_add]

theorem value_projection [NeZero r] (hu : 1 ≤ u) (hr : 10000000*u ≤ log r)
    (hs : 0 < s) (hs' : log s ≤ u) (hc : ∀ i j, i ≠ j → |⟪V x i,V x j⟫_ℝ| ≤ √(s/r))
    (i j : Fin m) : |⟪V x j,V x i⟫_ℝ-(if i = j then 1 else 0)| ≤ exp (-10*u) := by
  by_cases hij : i = j
  · subst j
    simp [mem_sphere_zero_iff_norm.mp (x i).2.property,(exp_pos _).le]
  rw [ite_eq_right hij,sub_zero]
  have hr₀ := NeZero.pos r
  refine (hc j i (Ne.symm hij)).trans ((log_le_iff_le_exp (by positivity)).mp ?_)
  rw [log_sqrt (by positivity),log_div (by positivity) (by positivity)]
  linarith

theorem path_step [NeZero r] (hu : 1 ≤ u) (hr : 10000000*u ≤ log r)
    (hs : 0 < s) (hs' : log s ≤ u) (hc : ∀ i j, i ≠ j → |⟪V x i,V x j⟫_ℝ| ≤ √(s/r))
    (h : StageBounds x I P M (W n) L u δ n)
    (hb : BatchChange x P J M N (W n) (U n) ρ L u)
    (i : Fin m) (hi : i ∈ P ∪ J) (j : Fin m) (hj : j ∈ P ∪ J) (hia : a i ≤ n+1) :
    |Y N x i j - (Y M x i j - ρ i j + (if a i = n+1 ∧ i = j then w i else 0))| ≤
      exp (-10*u) * (1 + if 0 < a i then w i else 0) := by
  have hv := (batch_weight hb i).1
  have hw := (stage_weight h i).1
  have he : (if 0 < a i then w i else 0) = W n i + U n i := by
    have he₀ := congrFun (path_weight (w := w) (a := a) (n := n)) i
    simpa only [Pi.add_apply,hia,and_true] using he₀.symm
  have he' : (if a i = n+1 ∧ i = j then w i else 0) =
      U n i * (if i = j then 1 else 0) := by
    by_cases hij : i = j <;> simp [hij]
  rw [he,he']
  have hh := (hb.score i hi j hj).trans
    (mul_le_mul (exp_le_exp.mpr (by linarith : -500*u ≤ -10*u))
      (show 1+(if i = j then W n i else 0) ≤ 1+W n i by split <;> linarith)
      (by split <;> linarith) (exp_pos _).le)
  have hv' := value_projection hu hr hs hs' hc i j
  rw [show Y N x i j - (Y M x i j - ρ i j + U n i * (if i = j then 1 else 0)) =
    (Y N x i j-U n i*⟪V x j,V x i⟫_ℝ-(Y M x i j-ρ i j)) +
    U n i*(⟪V x j,V x i⟫_ℝ-(if i = j then 1 else 0)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hv]
  exact (add_le_add hh (mul_le_mul_of_nonneg_left hv' hv)).trans_eq (by ring)

theorem path_fresh [NeZero r] (hu : 1 ≤ u) (hr : 10000000*u ≤ log r)
    (hs : 0 < s) (hs' : log s ≤ u) (hc : ∀ i j, i ≠ j → |⟪V x i,V x j⟫_ℝ| ≤ √(s/r))
    (hp : ∀ i, i ∈ P ↔ a i ≤ n) (hj : ∀ i, i ∈ J ↔ a i = n+1)
    (h : StageBounds x I P M (W n) L u δ n)
    (ht : StageTests x I P M (W n) L u δ s)
    (hfr : ∀ i j,
        (i ∈ J → (j ∈ J ∨ ‖B M x j‖^2 ≤ (1+δ/100)*m/r) → |Y M x i j| ≤ 1.5) ∧
        (i ∉ J → j ∈ J → ‖A M x i-W n i • V x i‖^2 ≤ (1+δ/100)*m/d →
          |Y M x i j| ≤ 1.5 + |W n i| * |⟪V x j,V x i⟫_ℝ|))
    (i j : Fin m) (hij : max (a i) (a j) = n+1) :
    |Y M x i j| ≤ 1.5 + (if 0 < a i ∧ a i ≤ n then exp (-10*u)*w i else 0) := by
  have hh := (stage_weight h i).1
  rw [show (if 0 < a i ∧ a i ≤ n then exp (-10*u)*w i else 0) = exp (-10*u)*W n i
      by by_cases ht₀ : 0 < a i ∧ a i ≤ n <;> simp [ht₀]]
  by_cases hi : i ∈ J
  · refine ((hfr i j).1 hi ?_).trans (le_add_of_nonneg_right (by positivity))
    by_cases hj' : j ∈ J
    · exact Or.inl hj'
    exact Or.inr (ht.row j ((hp j).mpr (by rw [hj] at hj'; omega)))
  have hi' := (hp i).mpr (by rw [hj] at hi; omega)
  have hj' := (hj j).mpr (by rw [hj] at hi; omega)
  have he : i ≠ j := fun h => hi (h.symm ▸ hj')
  have hv := value_projection hu hr hs hs' hc i j
  rw [ite_eq_right he,sub_zero] at hv
  refine ((hfr i j).2 hi hj' (ht.col i hi')).trans ?_
  rw [abs_of_nonneg hh,mul_comm]
  exact add_le_add_right (mul_le_mul_of_nonneg_right hv hh) _

end CausalEraseGatesRaiseLinearAttentionRecall
