/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.BatchGate
public import CausalEraseGatesRaiseLinearAttentionRecall.BatchMeasurable

/-!
# Single-value omissions after an erase batch
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
variable {r d m : ℕ} [NeZero d] {J : Finset (Fin m)} {l : List (Fin m)}
    (S : Sample r d m → Matrix (Fin r) (Fin d) ℝ)
    (D : Sample r d m → Matrix (Fin d) (Fin d) ℝ)
    (hs : Measurable S) (hd : Measurable D)
    (hf : ∀ x y, (∀ i ∉ J, x i = y i) → S x = S y ∧ D x = D y)
    (hl : l.Nodup) (hj : l.toFinset = J)
local notation "K" => (fun (x : Sample r d m) i => Prod.fst (x i))
local notation "F" => (fun (x : Sample r d m) i => (d:ℝ)*(d+2)/2*
  (WithLp.ofLp (Subtype.val (K x i)) ⬝ᵥ (D x *ᵥ WithLp.ofLp (Subtype.val (K x i)))) - (d:ℝ)/2*Matrix.trace (D x))
local notation "b" => (fun x i => ite (F x i ∈ Set.Icc (0:ℝ) 1) (F x i) 0)
local notation "X" => (fun x i => (1 : Matrix (Fin d) (Fin d) ℝ) - b x i • vecMulVec (WithLp.ofLp (Subtype.val (K x i))) (WithLp.ofLp (Subtype.val (K x i))))
local notation "P" => (fun x (p : List (Fin m)) => List.prod (List.map (X x) p))

include hs hd hf hl hj in
set_option maxHeartbeats 600000 in
/-- Decomposition for (3.10) following an erase epoch. All products
in the omitted state can still depend on the omitted key. -/
theorem erase_omissions :
    let R := fun x => l.foldl (fun M t => M * X x t +
      (4:ℝ) • vecMulVec (x t).2.val (x t).1.val) (S x)
    ∃ (M : Fin m → Sample r d m → Matrix (Fin r) (Fin d) ℝ)
      (k : Fin m → Sample r d m → EuclideanSpace ℝ (Fin d)),
      (∀ j ∈ J, Measurable (M j)) ∧
      (∀ j ∈ J, ∀ x y, (x j).1 = (y j).1 → (∀ i, i ≠ j → x i = y i) → M j x = M j y) ∧
      (∀ j ∈ J, ∀ x, ‖k j x‖ ≤ 1) ∧
      ∀ j ∈ J, ∀ x, R x = M j x + (4:ℝ) • vecMulVec (x j).2.val (k j x).ofLp := by
  intro R
  let q := fun t => l.drop (l.idxOf t + 1)
  let k := fun t x => ((P x (q t))ᵀ).toEuclideanLin (x t).1.val
  let Y := fun x t => vecMulVec (x t).2.val (k t x).ofLp
  refine ⟨fun j x => S x * P x l + (4:ℝ) • ∑ i ∈ J.erase j, Y x i,k,
    fun j _ => ?_,fun j hj' x y hk h => ?_,fun j _ x => ?_,fun j hj' x => ?_⟩
  · have hp : Measurable fun x => S x * P x l := by
      refine Measurable.of_eval_matrix _ fun i j => ?_
      simp only [mul_apply]
      exact Finset.measurable_fun_sum _ fun t _ =>
        hs.eval_matrix.mul (subproduct_measurable D hd l).eval_matrix
    refine hp.add ((measurable_const (a := (4:ℝ))).smul
      (Finset.measurable_fun_sum _ fun i _ => ?_))
    have hk : Measurable (k i) := repair_eval_measurable
      (transpose_measurable (subproduct_measurable D hd (q i))) (by fun_prop)
    refine Measurable.of_eval_matrix _ fun a e => ?_
    exact (value_coord i a).mul (show Measurable fun x => k i x e by fun_prop)
  · have hout : ∀ t ∉ J, x t = y t := fun t ht => h t (fun e => ht (e.symm ▸ hj'))
    have hp (p) : P x p = P y p := by
      refine subproduct_fixed D (fun a z ha => (hf a z ha).2) _ x y hout fun t _ => ?_
      by_cases ht : t = j
      · exact ht.symm ▸ hk
      exact congrArg Prod.fst (h t ht)
    dsimp only
    rw [(hf x y hout).1]
    refine congrArg₂ (· + ·) (congrArg (S y * ·) (hp l)) (congrArg ((4:ℝ) • ·) ?_)
    refine Finset.sum_congr rfl fun i hi => ?_
    have he := hp (q i)
    dsimp only at he
    simp only [Y,k,he,h i (Finset.mem_erase.mp hi).1]
  · exact contraction_unit _ ((transpose_norm _).trans_le
      (product_contraction (K x) (b x) (q j) (fun t _ => erase_clipped D x t))) _
  have he : R x = S x * P x l + (4:ℝ) • ∑ t ∈ J, Y x t := by
    rw [← Finset.sum_attach]
    exact batch_dynamics hl hj x (b x) (S x)
  dsimp only
  rw [he,add_assoc,← smul_add,Finset.sum_erase_add _ _ hj']
end CausalEraseGatesRaiseLinearAttentionRecall
