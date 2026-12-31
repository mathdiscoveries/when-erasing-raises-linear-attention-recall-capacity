/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.KeyIndicator
public import CausalEraseGatesRaiseLinearAttentionRecall.ListImage

/-!
# Readout of the centered matrix on a sample key
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {r d m D : ℕ} (k : Fin m → Direction d)
  (L : ι → Direction r → Finset (Fin m))
  [NeZero r] (hm : ∀ i j, MeasurableSet {t | j ∈ L i t}) (hl : ∀ i t, (L i t).card ≤ D)
  (p : Fin m) {A : ℝ} (ha : 0 ≤ A) (hk : ∀ j, p ≠ j → |⟪(k p).val,(k j).val⟫_ℝ| ≤ A)
  {q N a : ℝ} (hn : (∑ i, ∑ j, (spherical r).real {t | j ∈ L i t}) ≤ N)
  (hq : (∑ i, (spherical r).real {t | p ∈ L i t}) ≤ q)
  (hp : 0 < a)

include hm hl ha hk hn hq hp

theorem correction_image (hu : D*A ≤ a/4) (hv : N*(D*A)^2 ≤ (a/4)^2)
    (s : ℝ) (b : ℕ) :
    (Measure.pi fun _ : ι => spherical r).real
      {x | (Finset.univ.filter fun i => p ∈ L i (x i)).card ≤ b ∧
        a*s + q + b ≤ ‖(listCorrection k L x).toEuclideanLin (k p).val‖} ≤
      exp (1-s) * exp (5/16) := by
  let _ := spherical_probability r
  have he := list_image k L hm hl (fun j => if j = p then 1 else 0)
    (fun _ => by split <;> norm_num) (k p) ha (indicator_key k p ha hk)
    hn ((indicator_budget L p).trans_le hq) hp hu hv s
  refine (measureReal_mono ?_).trans he
  rintro x ⟨hx,h⟩
  simp only [Set.mem_ofPred_eq,indicator_count]
  exact le_trans (add_le_add le_rfl (Nat.cast_le.mpr hx)) h
end CausalEraseGatesRaiseLinearAttentionRecall
