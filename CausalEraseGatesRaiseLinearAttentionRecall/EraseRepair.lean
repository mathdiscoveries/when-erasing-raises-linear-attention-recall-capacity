/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.EraseScaling
public import CausalEraseGatesRaiseLinearAttentionRecall.EraseSize
public import CausalEraseGatesRaiseLinearAttentionRecall.EraseColumn
public import CausalEraseGatesRaiseLinearAttentionRecall.EraseScore

/-!
# Finite deterministic estimates for a symmetric repair
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix
open scoped InnerProductSpace RealInnerProductSpace Matrix.Norms.L2Operator
variable {m r d D : ℕ} (B : Finset (Fin m × Fin m)) (k : Fin m → Direction d)
  (v : Fin m → Direction r) (S : Matrix (Fin r) (Fin d) ℝ)
  (I : Finset (Fin m)) {a A Z R W : ℝ}
local notation "K" => (fun (i : Fin m) => Subtype.val (k i))
local notation "V" => (fun (i : Fin m) => Subtype.val (v i))
local notation "u" => (fun (i : Fin m) => Matrix.toEuclideanLin (Matrix.transpose S) (V i))
local notation "y" => (fun (i : Fin m) => (2/‖u i‖^2 : ℝ) • u i)
local notation "G" => (∑ p ∈ B, vecMulVec (WithLp.ofLp (y (Prod.snd p))) (WithLp.ofLp (K (Prod.fst p))))
local notation "H" => (G + Gᵀ)
local notation "c" => (2/a)
set_option maxHeartbeats 600000 in
/-- Section 3.7, (3.11) before the cutoff. I contains the past indices,
and B consists of flagged main queries paired with recent values.
The norm lower bound and the diagonal and off-diagonal overlaps with all past
keys are needed only for the adjoint vectors of flagged values; the overlap with
flagged main keys and the off-diagonal Gram bound against flagged values are
needed for every past value. -/
theorem erase_repair (ha : 0 < a) (hA : 0 ≤ A) (hz : 0 ≤ Z) (hr : 0 ≤ R)
    (hw : 0 ≤ W) (hi : ∀ p ∈ B, p.1 ∈ I ∧ p.2 ∈ I)
    (hD : ∀ i, (B.filter fun p => p.1 = i).card ≤ D)
    (hD' : ∀ j, (B.filter fun p => p.2 = j).card ≤ D)
    (hk : ∀ i ∈ I, ∀ p ∈ B, p.1 ≠ i → |⟪K p.1,K i⟫_ℝ| ≤ A)
    (hu : ∀ p ∈ B, a ≤ ‖u p.2‖^2)
    (hu' : ∀ p ∈ B, ∀ l ∈ I, p.2 ≠ l → |⟪u p.2,u l⟫_ℝ| ≤ Z)
    (hm : ∀ p ∈ B, ∀ l ∈ I, |⟪u l,K p.1⟫_ℝ| ≤ R)
    (ho : ∀ p ∈ B, ∀ i ∈ I, p.2 ≠ i → |⟪u p.2,K i⟫_ℝ| ≤ R)
    (hd : ∀ p ∈ B, |⟪u p.2,K p.2⟫_ℝ| ≤ W) :
    (H).IsHermitian ∧
    √((Hᵀ*H).trace) ≤ 2*√(B.card*(D*(c*2) + c*(c*Z)*(D + B.card*A))) ∧
    (∀ i ∈ I, ‖S.toEuclideanLin ((H).toEuclideanLin (K i))‖ ≤
      (D + B.card*A)*(‖S‖*(2/√a)) + (D*(c*W) + B.card*(c*R))*‖S‖) ∧
    ∀ i ∈ I, ∀ l ∈ I, |⟪V l,S.toEuclideanLin ((H).toEuclideanLin (K i))⟫_ℝ -
      (if (i,l) ∈ B then 2 else 0)| ≤
      D*(2*A) + c*Z*(D + B.card*A) + R*(D*(c*W) + B.card*(c*R)) := by
  have hf (i) (p : Fin m × Fin m) (hp : p ∈ B) (he : p.2 = i) :
      |⟪y p.2,K i⟫_ℝ| ≤ c*W := by
    subst i
    exact scaled_overlap ha (hu p hp) (hd p hp)
  have he (i) (hit : i ∈ I) (p : Fin m × Fin m) (hp : p ∈ B) (hne : p.2 ≠ i) :
      |⟪y p.2,K i⟫_ℝ| ≤ c*R := scaled_overlap ha (hu p hp) (ho p hp i hit hne)
  refine ⟨erase_symmetric B k y,erase_size B k y hA (by positivity) (by positivity)
    hD hD' (fun p hp => hk _ (hi p hp).1) (fun p hp => scaled_energy ha (hu p hp))
    (fun p hp q hq hne => scaled_gram ha (hu q hq) (hu p hp) (hu' q hq _ (hi p hp).2 hne)),
    fun i hit => ?_,fun i hit l hl => ?_⟩
  · refine erase_column B k y S i hA (by positivity) (by positivity) (by positivity)
      (norm_nonneg _) (hD i) (hD' i) (hk i hit) (hf i) (he i hit) ?_ ?_
    · intro p hp
      exact (l2_opNorm_mulVec S (y p.2)).trans
        (mul_le_mul_of_nonneg_left (scaled_pairing ha (hu p hp)).2 (norm_nonneg _))
    · intro p _
      have h := l2_opNorm_mulVec S (K p.1)
      rwa [mem_sphere_zero_iff_norm.mp (k p.1).property,mul_one] at h
  rw [← LinearMap.adjoint_inner_left,← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    conjTranspose_eq_transpose_of_trivial]
  refine erase_score B k y i l (u l) hA (by positivity) (by positivity) hr (by positivity)
    (hD i) hD' (hk i hit) ?_ ?_ (fun p hp => hm p hp l hl) (hf i) (he i hit)
  · intro p hp h
    subst l
    exact (scaled_pairing ha (hu p hp)).1
  · intro p hp h
    rw [real_inner_comm]
    exact scaled_overlap ha (hu p hp) (hu' p hp l hl h)
end CausalEraseGatesRaiseLinearAttentionRecall
