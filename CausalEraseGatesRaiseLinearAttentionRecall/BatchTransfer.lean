/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.RepairSection
public import CausalEraseGatesRaiseLinearAttentionRecall.ListCorrection

/-!
# Transferring tests on centered batches to the sample law
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d m D : ℕ} [NeZero r] [NeZero d]
  (J : Finset (Fin m)) (L : Sample r d m → J → Direction r → Finset (Fin m))
  (hm : ∀ i j, MeasurableSet {p : Sample r d m × Direction r | j ∈ L p.1 i p.2})
  (hf : ∀ z z' : Sample r d m, (∀ i, (z' i).1 = (z i).1) →
    (∀ i ∉ J, (z' i).2 = (z i).2) → L z' = L z)
local notation "K" => (fun (z : Sample r d m) i => Prod.fst (z i))
local notation "V" => (fun (z : Sample r d m) i => Prod.snd (z i))
local notation "B" => (fun (z : Sample r d m) (i : J) => Prod.snd (z (Subtype.val i)))
local notation "G" => (fun z => listCorrection (K z) (L z) (B z))

omit [NeZero d] in
include hm in
theorem batch_measurable : Measurable G :=
  correction_measurable (k := K) (x := B) (fun _ => by fun_prop) hm (fun _ => by fun_prop)

omit [NeZero r] [NeZero d] in
include hm in
theorem batch_frozen (z : Sample r d m) (i : J) (j : Fin m) :
    MeasurableSet {t | j ∈ L z i t} :=
  (measurable_const (a := z) |>.prodMk measurable_id) (hm i j)

include hf in
/-- Transfer a test on the centered matrix, the sample and the realized
lists, allowing a restriction to good keys. -/
theorem batch_transfer
    (P : (Fin m → Direction d) → (Fin m → Direction r) →
      (J → Finset (Fin m)) → Matrix (Fin r) (Fin d) ℝ → Prop)
    (hP : MeasurableSet {z | P (K z) (V z) (fun i => L z i (B z i)) (G z)})
    {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ z : Sample r d m, (Measure.pi fun _ : J => spherical r).real
      {x | P (K z) (fun i => if hi : i ∈ J then x ⟨i,hi⟩ else V z i)
        (fun i => L z i (x i)) (listCorrection (K z) (L z) x)} ≤ p) :
    (sampleLaw r d m).real {z | P (K z) (V z) (fun i => L z i (B z i)) (G z)} ≤ p := by
  let _ := spherical_probability r
  refine repair_section J hP hp fun z => (measureReal_mono ?_ (measure_ne_top _ _)).trans (h z)
  intro x hx
  let w : Sample r d m := fun i => (K z i, if hi : i ∈ J then x ⟨i,hi⟩ else V z i)
  have he : B w = x := by funext i; simp [w,i.property]
  have hl : L w = L z := hf z w (fun _ => rfl) (fun i hi => by simp [w,hi])
  change P (K z) (V w) (fun i => L w i (B w i)) (listCorrection (K z) (L w) (B w)) at hx
  rw [he,hl] at hx
  exact hx
end CausalEraseGatesRaiseLinearAttentionRecall
