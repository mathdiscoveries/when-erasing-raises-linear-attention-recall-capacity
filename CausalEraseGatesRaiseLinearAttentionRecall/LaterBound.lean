/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.LaterShort
public import CausalEraseGatesRaiseLinearAttentionRecall.BatchBounds
public import CausalEraseGatesRaiseLinearAttentionRecall.HitIndicator

/-!
# A single batch for subsequent write repairs
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d m D : ℕ} 
    (I J : Finset (Fin m)) (S : Sample r d m → Matrix (Fin r) (Fin d) ℝ)
    (hm : Measurable S)
    (hf : ∀ x y, (∀ i, i ∉ J → x i = y i) → S x = S y)
    (hd : Disjoint I J)
    {C E τ g : ℝ}
local notation "W" => (fun (x : Sample r d m) i => Matrix.toEuclideanLin (S x)
  (Subtype.val (Prod.fst (x i))))
local notation "V" => (fun (x : Sample r d m) j => Subtype.val (Prod.snd (x j)))
local notation "K" => (fun (x : Sample r d m) j => Subtype.val (Prod.fst (x j)))
local notation "L" => (fun (x : Sample r d m) (i : J) =>
  dangerList D I (W x) C τ (Prod.snd (x (Subtype.val i))))
local notation "G" => (fun (x : Sample r d m) => repairBatch J (fun _ => I) C τ S D x)
local notation "Y" => (fun (x : Sample r d m) => (2:ℝ) • (G x))

theorem twice_frobenius (M : Matrix (Fin r) (Fin d) ℝ) :
    √((((2:ℝ) • M)ᵀ * ((2:ℝ) • M)).trace) = 2 * √((Mᵀ*M).trace) := by
  rw [transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,trace_smul,
    smul_eq_mul,Real.sqrt_mul (by norm_num),← sq,Real.sqrt_sq (by norm_num)]

theorem later_bound (x : Sample r d m) {A R H a b c e f : ℝ}
    (hb : BatchBounds x I J (L x) (G x) D A R H a b c e f)
    (hx : ∀ i ∈ I, ‖W x i‖^2 ≤ C)
    (hr : ∀ i ∈ I, (J.filter fun j => τ ≤ ⟪W x i,V x j⟫_ℝ).card < D)
    (hl : ∀ j ∈ J, (I.filter fun i => τ ≤ ⟪W x i,V x j⟫_ℝ).card < D)
    (hk : ∀ i j, i ≠ j → |⟪K x i,K x j⟫_ℝ| ≤ A)
    (hv : ∀ l, ∀ i ∈ J, |⟪V x l,V x i⟫_ℝ - (if i = l then 1 else 0)| ≤ R)
    (hcov : ‖∑ j ∈ I, vecMulVec (K x j).ofLp (K x j).ofLp‖ ≤ H) :
    √(((Y x)ᵀ * Y x).trace) ≤ 2*a ∧ ‖Y x‖ ≤ 2*c ∧
    (∀ l, ‖((Y x)ᵀ).toEuclideanLin (V x l)‖ ≤ 2*b) ∧
    (∀ p, ‖(Y x).toEuclideanLin (K x p)‖ ≤ 2*e) ∧
    (∀ p l, |⟪V x l,(Y x).toEuclideanLin (K x p)⟫_ℝ -
      2*(if l ∈ J ∧ p ∈ I ∧ τ ≤ ⟪W x p,V x l⟫_ℝ then 1 else 0)| ≤ 2*f) := by
  have hm' (i : J) (p) : p ∈ L x i ↔ p ∈ I ∧ τ ≤ ⟪W x p,V x i.val⟫_ℝ := by
    change p ∈ dangerList D I (W x) C τ (x i.val).2 ↔ _
    rw [danger_complete (hl _ i.property).le hx,Finset.mem_filter]
  have hn (p) : (Finset.univ.filter fun i => p ∈ L x i).card ≤ D := by
    by_cases hp : p ∈ I
    · apply le_trans _ (hr p hp).le
      exact hit_count J (L x) p _ (fun i hi =>
        Finset.mem_filter.mpr ⟨i.property,((hm' i p).mp hi).2⟩)
    have h (i : J) : p ∉ L x i := fun hi => hp ((hm' i p).mp hi).1
    simp [h]
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hb
  refine ⟨?_,?_,fun l => ?_,fun p => ?_,fun p l => ?_⟩
  · exact (twice_frobenius (G x)).trans_le (by gcongr)
  · dsimp only
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (h₂ hcov).le (by norm_num)
  · simp only [transpose_smul,map_smul,LinearMap.smul_apply,norm_smul,
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (h₃ l).le (by norm_num)
  · simp only [map_smul,LinearMap.smul_apply,norm_smul,
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (h₄ p (hk p) (hn p)).le (by norm_num)
  have hh := h₅ p l (hk p) (hn p) (fun i => hv l i.val i.property)
  have hi := hit_indicator J (L x) p l (l ∈ J ∧ p ∈ I ∧ τ ≤ ⟪W x p,V x l⟫_ℝ)
    (fun i hi => by rw [hm' i p,← hi]; simp only [i.property,true_and]) (fun h => h.1)
  rw [hi] at hh
  simp only [map_smul,LinearMap.smul_apply,real_inner_smul_right,← mul_sub,abs_mul,
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left hh.le (by norm_num)

end CausalEraseGatesRaiseLinearAttentionRecall
