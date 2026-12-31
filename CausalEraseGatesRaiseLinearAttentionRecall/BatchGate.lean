/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.BatchDynamics
public import CausalEraseGatesRaiseLinearAttentionRecall.FreshOmission
public import CausalEraseGatesRaiseLinearAttentionRecall.ProductMeasurable

/-!
# Subproducts for an erase matrix determined before the batch
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d m : ℕ} {J : Finset (Fin m)} {l : List (Fin m)}
    (D : Sample r d m → Matrix (Fin d) (Fin d) ℝ)
    (hd : Measurable D)
    (hd' : ∀ x y, (∀ t ∉ J, x t = y t) → D x = D y)
    (hl : l.Nodup) (hj : l.toFinset = J)
local notation "K" => (fun (x : Sample r d m) i => Prod.fst (x i))
local notation "F" => (fun (x : Sample r d m) i => (d:ℝ)*(d+2)/2*
  (WithLp.ofLp (Subtype.val (K x i)) ⬝ᵥ (D x *ᵥ WithLp.ofLp (Subtype.val (K x i)))) - (d:ℝ)/2*Matrix.trace (D x))
local notation "b" => (fun x i => ite (F x i ∈ Set.Icc (0:ℝ) 1) (F x i) 0)
local notation "X" => (fun x i => (1 : Matrix (Fin d) (Fin d) ℝ) - b x i • vecMulVec (WithLp.ofLp (Subtype.val (K x i))) (WithLp.ofLp (Subtype.val (K x i))))
local notation "P" => (fun x (p : List (Fin m)) => List.prod (List.map (X x) p))
local notation "L" => (fun (i : J) => List.take (List.idxOf (Subtype.val i) l) l)
local notation "R" => (fun (i : J) => List.drop (List.idxOf (Subtype.val i) l + 1) l)

theorem erase_clipped (x : Sample r d m) (i : Fin m) :
    b x i ∈ Set.Icc (0:ℝ) 1 := by
  dsimp only
  split
  · assumption
  · exact ⟨le_rfl,zero_le_one⟩

include hd in
theorem subproduct_measurable (p : List (Fin m)) :
    Measurable fun x => P x p :=
  product_list_measurable hd (k := K) (fun _ => by fun_prop) p

include hd' in
theorem subproduct_fixed (p : List (Fin m)) (x y : Sample r d m)
    (h : ∀ t ∉ J, x t = y t) (hk : ∀ t ∈ p, (x t).1 = (y t).1) :
    P x p = P y p := by
  dsimp only
  congr 1
  apply List.map_congr_left
  intro i hi
  simp only [hd' x y h,hk i hi]

include hd' hl hj in
theorem split_fixed (i : J) (x y : Sample r d m)
    (h : ∀ t, t ≠ i.val → x t = y t) :
    P x (L i) = P y (L i) ∧ P x (R i) = P y (R i) := by
  have hx : ∀ t ∉ J, x t = y t := fun t ht => h t (fun he => ht (he.symm ▸ i.property))
  have hn := (batch_split hl hj i).2.2.1
  constructor
  · refine subproduct_fixed D hd' _ _ _ hx fun t ht => congrArg Prod.fst (h t ?_)
    intro he
    subst t
    exact hn (List.mem_append.mpr (.inl ht))
  · refine subproduct_fixed D hd' _ _ _ hx fun t ht => congrArg Prod.fst (h t ?_)
    intro he
    subst t
    exact hn (List.mem_append.mpr (.inr ht))

variable [NeZero d]
include hl hj in
theorem split_norms (x : Sample r d m) (i : J) {B H : ℝ}
    (hB : 0 ≤ B) (hu : ∀ t ∈ J, b x t ≤ B)
    (hc : ‖∑ t ∈ J, vecMulVec (K x t).val (K x t).val‖ ≤ H) :
    ‖P x (L i)‖ ≤ 1 ∧ ‖P x (R i)‖ ≤ 1 ∧
    ‖P x (L i)*P x (R i)-1‖ ≤ √(B*H) ∧ ‖P x (R i)-1‖ ≤ √(B*H) := by
  have ht := batch_split hl hj i
  have hn : (L i ++ R i).Nodup := ht.2.1
  have hs : (L i ++ R i).toFinset ⊆ J := ht.2.2.2
  have hb (t) (_ : t ∈ J) := erase_clipped D x t
  have h := subproduct_norm (K x) (b x) J hB hb hu hc _ hn hs
  rw [List.map_append,List.prod_append] at h
  refine ⟨product_contraction (K x) (b x) (L i) (fun t _ => erase_clipped D x t),
    product_contraction (K x) (b x) (R i) (fun t _ => erase_clipped D x t),h,
    subproduct_norm (K x) (b x) J hB hb hu hc _ (List.nodup_append'.mp hn).2.1 ?_⟩
  exact fun _ ht => hs (List.mem_toFinset.mpr (List.mem_append.mpr (.inr (List.mem_toFinset.mp ht))))
end CausalEraseGatesRaiseLinearAttentionRecall
