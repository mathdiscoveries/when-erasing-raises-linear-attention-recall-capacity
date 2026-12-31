/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.BlockUnion
public import CausalEraseGatesRaiseLinearAttentionRecall.Neighbours

/-!
# Encoding a cover as a sum with repeated poles
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
variable {n d m l : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "K" => EuclideanSpace ℝ (Fin d)
local notation "A" => (V →L[ℝ] K)
local notation "B" => (Fin l → V)

theorem encode_cover (X : A) (y : Fin m → Direction d)
    {t D : Finset (Fin m)} (ht : t.card+1 ≤ l) (u : Fin m → V)
    (hu : ∀ i ∈ t, ‖u i‖ ≤ 1) {c : ℝ}
    (h : ∀ j ∈ D, ∃ i ∈ t, c ≤ ⟪X (u i),(y j).val⟫_ℝ) :
    ∃ (f : Fin m → Fin l) (v : B), ‖v‖ ≤ 1 ∧
      D.card*c ≤ ∑ j, ⟪X (v (f j)),(y j).val⟫_ℝ := by
  classical
  obtain ⟨e⟩ : Nonempty (Option (↥t) ↪ Fin l) :=
    Function.Embedding.nonempty_of_card_le (by simpa using ht)
  let w : Option (↥t) → V := fun a => a.elim 0 (fun i => u i.val)
  have hw (a) : ‖w a‖ ≤ 1 := by
    cases a with
    | none => simp [w]
    | some i => exact hu i.val i.property
  let v : B := fun i => w (Function.invFun e i)
  have hv : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => hw _
  have hh (j) : ∃ i : Option (↥t), (if j ∈ D then c else 0) ≤ ⟪X (w i),(y j).val⟫_ℝ := by
    split
    · rename_i hj
      obtain ⟨i,hi,he⟩ := h j hj
      exact ⟨some ⟨i,hi⟩,he⟩
    · exact ⟨none,by simp [w]⟩
  choose g hg using hh
  refine ⟨fun j => e (g j),v,hv,?_⟩
  calc
    _ = ∑ j, if j ∈ D then c else 0 := by
      rw [← Finset.sum_filter]
      simp
    _ ≤ _ := Finset.sum_le_sum fun j _ => by
      dsimp only [v]
      rw [Function.leftInverse_invFun e.injective (g j)]
      exact hg j

theorem cover_limit {q : ℕ} (hq : 0 < q) {y : Fin m → Direction d}
    (s : Finset (Fin m)) (R : Fin m → Fin m → Prop)
    [DecidableRel R] (hsym : ∀ i j, R i j ↔ R j i)
    (X : A) (hX : ‖X‖ ≤ 1) (u : Fin m → V) (hu : ∀ i ∈ s, ‖u i‖ ≤ 1)
    {c : ℝ} (hc : 0 < c)
    (hr : ∀ i ∈ s, ∀ j ∈ s, R i j → c ≤ ⟪X (u i),(y j).val⟫_ℝ)
    (h : ∀ (f : Fin m → Fin (m/q+1)) (Y : A), ‖Y‖ ≤ 1 →
      ∀ v : Fin (m/q+1) → V, ‖v‖ ≤ 1 →
      ∑ j, ⟪Y (v (f j)),(y j).val⟫_ℝ ≤ s.card*c/4) :
    ∃ g ⊆ s, s.card ≤ 2*g.card ∧ ∀ i ∈ g, (s.filter (R i)).card ≤ 4*q := by
  refine sparse_neighbours s R hsym hq ?_
  intro t ht D hD htD hR
  have htm : t.card ≤ m/q := (Nat.le_div_iff_mul_le hq).mpr
    ((mul_comm _ _).le.trans (htD.trans (D.card_le_univ.trans_eq (Fintype.card_fin _))))
  obtain ⟨f,v,hv,he⟩ := encode_cover X y (D := D) (t := t) (c := c)
    (Nat.add_le_add_right htm 1) u (fun i hi => hu i (ht hi)) (by
      intro j hj
      obtain ⟨i,hi,hij⟩ := hR j hj
      exact ⟨i,hi,hr i (ht hi) j (hD hj) hij⟩)
  have hh : (4:ℝ)*D.card ≤ s.card :=
    le_of_mul_le_mul_right (by linarith [he.trans (h f X hX v hv)]) hc
  exact_mod_cast hh

end CausalEraseGatesRaiseLinearAttentionRecall
