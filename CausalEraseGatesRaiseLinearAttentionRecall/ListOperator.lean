/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.ListLeft
public import CausalEraseGatesRaiseLinearAttentionRecall.ListRight

/-!
# Operator concentration for list corrections
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder InnerProductSpace RealInnerProductSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {r d m D : ℕ} [NeZero r]
  (k : Fin m → Direction d) (L : ι → Direction r → Finset (Fin m))
  (hm : ∀ i j, MeasurableSet {t | j ∈ L i t}) (hl : ∀ i t, (L i t).card ≤ D)

include hm hl in
/-- The operator test of Lemma 3.1(4) on the independent product
obtained by fixing the list rules and keys. -/
theorem list_operator [NeZero d] {N R a : ℝ}
    (hn : (∑ i, ∑ j, (spherical r).real {t | j ∈ L i t}) ≤ N)
    (I : Finset (Fin m)) {q C : ℝ} (hq : 0 ≤ q)
    (hi : ∀ i t, L i t ⊆ I)
    (hp : ∀ j ∈ I, (∑ i, (spherical r).real {t | j ∈ L i t}) ≤ q)
    (hk : ∀ z : Direction d, (∑ j ∈ I, ⟪z.val,(k j).val⟫_ℝ^2) ≤ C)
    (hR : 0 ≤ R) (ha : 0 < a) (hu : (D:ℝ) ≤ a/128)
    (hv : N * (R * D)^2 + Fintype.card ι * (2 * exp (-(r:ℝ)*R^2/2) * (D:ℝ)^2) ≤ a^2/48)
    (hw : D*(q*C) ≤ a^2/48) (s : ℝ) :
    let H (i : ι) (t : Direction r) := ∑ j ∈ L i t, (k j).val
    let Y (i : ι) (t : Direction r) := vecMulVec t.val (H i t).ofLp
    let G (x : ι → Direction r) := ∑ i, (Y i (x i) - ∫ t, Y i t ∂spherical r)
    (Measure.pi fun _ : ι => spherical r).real {x | a*s ≤ ‖G x‖} ≤
      4 * (r + d : ℝ) * exp (-s) := by
  intro H Y G
  let _ := spherical_probability r
  have h := raw_concentration (spherical r) (Y := Y) ha (list_rank_measurable k L hm)
    (fun i t => (list_rank_bound k L hl i t).trans hu) (list_left k L hm hl hn hR hv)
    (list_right k L hm hl I hq hi hp hk hw) s
  simpa only [Fintype.card_fin] using h

end CausalEraseGatesRaiseLinearAttentionRecall
