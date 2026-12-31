/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.States

/-!
# Late updates with the distinguished write separated from all perturbations
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix

theorem score_step {r d : ℕ} (S : Matrix (Fin r) (Fin d) ℝ)
    (k x : Direction d) (v y : Direction r) (b w : ℝ) :
    y.val ⬝ᵥ ((S * (1 - b • vecMulVec k.val k.val) + w • vecMulVec v.val k.val) *ᵥ x.val) =
      y.val ⬝ᵥ (S *ᵥ x.val) + (k.val ⬝ᵥ x.val) *
        (w * (y.val ⬝ᵥ v.val) - b * (y.val ⬝ᵥ (S *ᵥ k.val))) := by
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, add_mulVec, sub_mulVec,
    smul_mulVec, smul_mulVec, ← mulVec_mulVec, vecMulVec_mulVec, vecMulVec_mulVec,
    mulVec_smul, dotProduct_add, dotProduct_sub]
  simp only [dotProduct_smul, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  ring

variable {N n : ℕ} {V K : Fin N → Fin N → ℝ} {b w : Fin N → ℝ}
    {Y : ℕ → Fin N → Fin N → ℝ} {A R c W X U : ℝ}

theorem window_sum
    (step : ∀ t v i : Fin N, Y (t.val+1) v i =
      Y t.val v i + K t i * (w t*V v t - b t*Y t.val v t))
    (hA : 0 ≤ A) (hR : 0 ≤ R) (hc : 0 ≤ c) (hW : 0 ≤ W)
    (hb : ∀ t : Fin N, n ≤ t.val → b t ∈ Set.Icc 0 c)
    (hw : ∀ t : Fin N, n ≤ t.val → |w t| ≤ W)
    (v : Fin N) (hv : V v v = 1)
    (hV : ∀ t : Fin N, n ≤ t.val → t ≠ v → |V v t| ≤ R)
    {l u : ℕ} (hn : n ≤ l) (hl : l ≤ u) (hu : u ≤ N) (i : Fin N)
    (hK : ∀ t : Fin N, l ≤ t.val → t.val < u → |K t i| ≤ A)
    (hy : ∀ t : Fin N, l ≤ t.val → t.val < u → |Y t.val v t| ≤ X) :
    |Y u v i - Y l v i - (if l ≤ v.val ∧ v.val < u then K v i*w v else 0)| ≤
      ((u-l:ℕ):ℝ) * (A*(W*R+c*X)) := by
  induction u, hl using Nat.le_induction with
  | base => simp [show ¬ (l ≤ v.val ∧ v.val < l) by omega]
  | succ u hlu ih =>
    let t : Fin N := ⟨u,hu⟩
    have ht : n ≤ t.val := hn.trans hlu
    have hk := hK t hlu (Nat.lt_succ_self u)
    have he : |b t * Y u v t| ≤ c*X := by
      rw [abs_mul, abs_of_nonneg (hb t ht).1]
      exact mul_le_mul (hb t ht).2 (hy t hlu (Nat.lt_succ_self u)) (abs_nonneg _) hc
    have hd := ih (by omega) (fun j h h' => hK j h (by omega)) (fun j h h' => hy j h (by omega))
    have hnew : |K t i * (w t*V v t - b t*Y u v t - (if t = v then w t else 0))| ≤
        A*(W*R+c*X) := by
      rw [abs_mul]
      refine mul_le_mul hk ?_ (abs_nonneg _) hA
      split
      · next eq =>
        rw [show V v t = 1 by rw [eq,hv],mul_one,sub_right_comm,sub_self,zero_sub,abs_neg]
        exact he.trans (le_add_of_nonneg_left (by positivity))
      · next ne =>
        rw [sub_zero]
        refine (abs_sub _ _).trans (add_le_add ?_ he)
        rw [abs_mul]
        exact mul_le_mul (hw t ht) (hV t ht ne) (abs_nonneg _) hW
    have eq : Y (u+1) v i - Y l v i - (if l ≤ v.val ∧ v.val < u+1 then K v i*w v else 0) =
        (Y u v i - Y l v i - (if l ≤ v.val ∧ v.val < u then K v i*w v else 0)) +
          K t i * (w t*V v t - b t*Y u v t - (if t = v then w t else 0)) := by
      rw [show Y (u+1) v i = _ from step t v i]
      by_cases h : t = v
      · have hv' : v.val = u := by rw [← h]
        simp only [h,hv',hlu,and_self,lt_self_iff_false,and_false,ite_false,
          Nat.lt_succ_self,ite_true]
        ring
      · have heq : (l ≤ v.val ∧ v.val < u+1) ↔ (l ≤ v.val ∧ v.val < u) := by
          have : u ≠ v.val := fun he' => h (Fin.ext he')
          omega
        simp only [heq, ite_eq_right h]
        change Y u v i + K t i * (w t*V v t - b t*Y u v t) - _ - _ = _
        ring
    rw [eq, Nat.succ_sub hlu, Nat.cast_succ, add_mul, one_mul]
    exact (abs_add_le _ _).trans (add_le_add hd hnew)

end CausalEraseGatesRaiseLinearAttentionRecall
