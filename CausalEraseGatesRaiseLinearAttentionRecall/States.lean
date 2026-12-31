/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Measurable

/-!
# All intermediate states of an admissible schedule are measurable and causal
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real



open MeasureTheory Matrix
variable {r d N : ℕ} {g : Schedule r d N} {b : Bool}

theorem memory_states (hg : Admissible b g) :
    ∃ S : ℕ → Sample r d N → Matrix (Fin r) (Fin d) ℝ,
      (∀ z, S 0 z = 0) ∧ (∀ z, S N z = memory g z) ∧
      (∀ t : Fin N, ∀ z : Sample r d N,
        let k : Fin d → ℝ := (z t).1.val
        let v : Fin r → ℝ := (z t).2.val
        let a := g t (fun i => z i.val)
        S (t.val+1) z = S t.val z * (1 - a.1 • vecMulVec k k) + a.2 • vecMulVec v k) ∧
      (∀ n i j, Measurable fun z => S n z i j) ∧
      ∀ n (z x : Sample r d N), (∀ t : Fin N, t.val < n → z t = x t) → S n z = S n x := by
  let update := fun (z : Sample r d N) (A : Matrix (Fin r) (Fin d) ℝ) (t : Fin N) =>
    let k : Fin d → ℝ := (z t).1.val
    let v : Fin r → ℝ := (z t).2.val
    let a := g t (fun i => z i.val)
    A * (1 - a.1 • vecMulVec k k) + a.2 • vecMulVec v k
  let S := fun n (z : Sample r d N) =>
    ((List.finRange N).take n).foldl (update z) 0
  have step (t : Fin N) (z : Sample r d N) :
      S (t.val+1) z = update z (S t.val z) t := by
    have ht : t.val < (List.finRange N).length := by simp
    simp [S, List.take_succ_eq_append_getElem ht]
  have hN (n : ℕ) (hn : N ≤ n) : S n = memory g := by
    funext z
    unfold S
    rw [List.take_of_length_le (by simpa using hn)]
    rfl
  refine ⟨S,fun z => rfl,congrFun (hN N le_rfl),step,?_,?_⟩
  · intro n
    induction n with
    | zero => exact fun _ _ => measurable_const
    | succ n ih =>
      intro i j
      by_cases hn : n < N
      · let t : Fin N := ⟨n,hn⟩
        simp_rw [show n+1 = t.val+1 from rfl,step t]
        have hm := gate_measurable hg t
        refine Measurable.add ?_ (hm.snd.mul ((value_coord t i).mul (key_coord t j)))
        simp only [mul_apply]
        exact Finset.measurable_fun_sum _ fun k _ =>
          (ih i k).mul (measurable_const.sub (hm.fst.mul ((key_coord t k).mul (key_coord t j))))
      · rw [hN _ (by omega)]
        exact memory_measurable hg i j
  · intro n
    induction n with
    | zero => exact fun _ _ _ => rfl
    | succ n ih =>
      intro z x h
      by_cases hn : n < N
      · let t : Fin N := ⟨n,hn⟩
        have ha : (fun i : Set.Iic t => z i.val) = (fun i => x i.val) :=
          funext fun i => h i.val (Nat.lt_succ_of_le i.property)
        change S (t.val+1) z = S (t.val+1) x
        rw [step,step,ih z x (fun u hu => h u (by omega))]
        simp only [update, h t (Nat.lt_succ_self n), ha]
        rfl
      · rw [show z = x from funext fun i => h i (by omega)]

end CausalEraseGatesRaiseLinearAttentionRecall
