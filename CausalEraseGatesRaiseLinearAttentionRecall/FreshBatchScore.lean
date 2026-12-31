/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.BatchGate

/-!
# Simultaneous score displacement on fresh queries in the old memory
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

variable [NeZero d] [NeZero r]
    (S : Sample r d m → Matrix (Fin r) (Fin d) ℝ)
    (hs : Measurable S)
    (hs' : ∀ x y, (∀ t ∉ J, x t = y t) → S x = S y)

include hd hd' hs hs' hl hj in
set_option maxHeartbeats 600000 in
/-- Simultaneous fresh queries against all values. The covariance and
upper bounds on the actual clipped rates enter as conditions on the sample. -/
theorem fresh_batch_score {a B : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) (H : ℝ) :
    (sampleLaw r d m).real {x | ¬ ∀ i : J,
      (∀ t ∈ J, b x t ≤ B) →
      ‖∑ t ∈ J, vecMulVec (K x t).val (K x t).val‖ ≤ H →
      ∀ j, |⟪(x j).2.val,(S x*P x l).toEuclideanLin (K x i.val).val⟫_ℝ -
        ⟪(x j).2.val,(S x).toEuclideanLin (K x i.val).val⟫_ℝ| ≤
          a*(√(B*H)*‖((S x)ᵀ).toEuclideanLin (x j).2.val‖) +
          B*(a*‖((S x)ᵀ).toEuclideanLin (x j).2.val‖)} ≤
      Fintype.card J*(m*(2*exp (-(d:ℝ)*a^2/2) + 2*exp (-(d:ℝ)*a^2/2))) := by
  let _ := sampleLaw_probability r d m
  refine failure_univ fun i => ?_
  have hf : ∀ x y, (∀ t, t ≠ i.val → x t = y t) → (x i.val).2 = (y i.val).2 → S x = S y :=
    fun x y h _ => hs' x y (fun t ht => h t (fun he => ht (he.symm ▸ i.property)))
  have ht := fresh_omitted_score S i.val hs hf ha (fun x => P x (L i)) (fun x => P x (R i))
    (subproduct_measurable D hd _) (subproduct_measurable D hd _)
    (fun x y h _ => split_fixed D hd' hl hj i x y h)
    (fun x => b x i.val) B (√(B*H))
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ht
  intro x hx h
  apply hx
  intro hu hc j
  have hn := split_norms D hl hj x i hB hu hc
  have hp : P x l = P x (L i) * X x i.val * P x (R i) := by
    change (l.map (X x)).prod = _
    conv => lhs; rw [(batch_split hl hj i).1,List.map_append,List.map_cons,List.prod_append,
      List.prod_cons,← Matrix.mul_assoc]
  rw [hp]
  exact h j hn.1 hn.2.1 hn.2.2.1 ⟨(erase_clipped D x i.val).1,hu _ i.property⟩
end CausalEraseGatesRaiseLinearAttentionRecall
