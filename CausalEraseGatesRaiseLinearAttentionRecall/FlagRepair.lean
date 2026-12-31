/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.FlagIncidence
public import CausalEraseGatesRaiseLinearAttentionRecall.RepairCut
public import CausalEraseGatesRaiseLinearAttentionRecall.EraseCorrection

/-!
# The actual threshold signal for the symmetric erase design
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix
open scoped InnerProductSpace RealInnerProductSpace Matrix.Norms.L2Operator
variable {m r d D : ℕ} (I J P : Finset (Fin m))
    (S M : Sample r d m → Matrix (Fin r) (Fin d) ℝ)
    (x : Sample r d m) {C τ a A Z R W η : ℝ}
local notation "K" => (fun i => Subtype.val (Prod.fst (x i)))
local notation "V" => (fun i => Subtype.val (Prod.snd (x i)))
local notation "u" => (fun i => Matrix.toEuclideanLin (Matrix.transpose (M x)) (V i))
local notation "w" => (fun i => Matrix.toEuclideanLin (S x) (K i))
local notation "L" => (fun j => dangerList D I w C τ (Prod.snd (x j)))
local notation "c" => (2/a)

set_option maxHeartbeats 600000 in
/-- Apply (3.11) directly to the truncated matrix in the schedule.
The budget test uses the count from the preceding danger lists. -/
theorem flag_repair (ha : 0 < a) (hA : 0 ≤ A) (hz : 0 ≤ Z) (hr : 0 ≤ R)
    (hw : 0 ≤ W) (hi : I ⊆ P) (hj : J ⊆ P)
    (hD : ∀ i ∈ I, (J.filter fun j => τ ≤ ⟪w i,V j⟫_ℝ).card < D)
    (hD' : ∀ j ∈ J, (I.filter fun i => τ ≤ ⟪w i,V j⟫_ℝ).card < D)
    (he : ∀ i ∈ I, ‖w i‖^2 ≤ C)
    (hk : ∀ i ∈ P, ∀ t ∈ I, t ≠ i → |⟪K t,K i⟫_ℝ| ≤ A)
    (hu : ∀ j ∈ J, a ≤ ‖u j‖^2)
    (hu' : ∀ j ∈ J, ∀ l ∈ P, j ≠ l → |⟪u j,u l⟫_ℝ| ≤ Z)
    (hm : ∀ t ∈ I, ∀ l ∈ P, |⟪u l,K t⟫_ℝ| ≤ R)
    (ho : ∀ j ∈ J, ∀ i ∈ P, j ≠ i → |⟪u j,K i⟫_ℝ| ≤ R)
    (hd : ∀ j ∈ J, |⟪u j,K j⟫_ℝ| ≤ W) :
    let n := ∑ j ∈ J, ((L j).card:ℝ)
    let G := eraseCorrection I J C τ S M D x
    let H := repairCut η G
    2*√(n*(D*(c*2) + c*(c*Z)*(D + n*A))) ≤ η →
    H = G ∧
    (∀ i ∈ P, ‖(M x).toEuclideanLin (H.toEuclideanLin (K i))‖ ≤
      (D + n*A)*(‖M x‖*(2/√a)) + (D*(c*W) + n*(c*R))*‖M x‖) ∧
    ∀ i ∈ P, ∀ l ∈ P, |⟪V l,(M x).toEuclideanLin (H.toEuclideanLin (K i))⟫_ℝ -
      (if i ∈ I ∧ l ∈ J ∧ τ ≤ ⟪w i,V l⟫_ℝ then 2 else 0)| ≤
      D*(2*A) + c*Z*(D + n*A) + R*(D*(c*W) + n*(c*R)) := by
  intro n G H hb
  let B := (I.product J).filter fun p => p.1 ∈ L p.2
  have ht (p) (h : p ∈ B) := Finset.mem_product.mp (Finset.mem_filter.mp h).1
  have hn : (B.card:ℝ) = n := flag_total I J w (fun j => (x j).2) C τ
  obtain ⟨h₁,h₂,h₃⟩ := flag_incidence I J w (fun j => (x j).2) C τ hD hD' he
  obtain ⟨_,hf,hcol,hscore⟩ := erase_repair B (fun i => (x i).1) (fun j => (x j).2)
    (M x) P ha hA hz hr hw (fun p hp => ⟨hi (ht p hp).1,hj (ht p hp).2⟩) h₁ h₂
    (fun i hip p hp => hk i hip _ (ht p hp).1) (fun p hp => hu _ (ht p hp).2)
    (fun p hp => hu' _ (ht p hp).2) (fun p hp => hm _ (ht p hp).1)
    (fun p hp => ho _ (ht p hp).2) (fun p hp => hd _ (ht p hp).2)
  rw [hn] at hf hcol
  have hcut : H = G := cut_small (hf.trans hb)
  rw [hcut]
  refine ⟨rfl,hcol,fun i hip l hl => ?_⟩
  have hf' := hscore i hip l hl
  rw [hn] at hf'
  have heq : (i,l) ∈ B ↔ i ∈ I ∧ l ∈ J ∧ τ ≤ ⟪w i,V l⟫_ℝ := h₃ i l
  simp only [heq] at hf'
  exact hf'
end CausalEraseGatesRaiseLinearAttentionRecall
