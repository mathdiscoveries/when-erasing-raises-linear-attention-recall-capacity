/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.TestLists

/-!
# Access to eligible keys in the centered repair
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d m D : ℕ} [NeZero r] (J : Finset (Fin m)) (E : J → Finset (Fin m))
    (S : Sample r d m → Matrix (Fin r) (Fin d) ℝ)
    (hS : Measurable S)
    (hf : ∀ z z' : Sample r d m, (∀ i, (z' i).1 = (z i).1) →
      (∀ i ∉ J, (z' i).2 = (z i).2) → S z' = S z)
local notation "K" => (fun (z : Sample r d m) i => Prod.fst (z i))
local notation "V" => (fun (z : Sample r d m) i => Prod.snd (z i))
local notation "B" => (fun (z : Sample r d m) (i : J) => Prod.snd (z (Subtype.val i)))
variable {C τ b q : ℝ}
local notation "W" => (fun (z : Sample r d m) j => Matrix.toEuclideanLin (S z)
  (Subtype.val (K z j)))
local notation "L" => (fun z (i : J) => dangerList D (E i) (W z) C τ)
local notation "G" => (fun z => listCorrection (K z) (L z) (B z))

omit [NeZero r] in
/-- Later keys do not enter the centering integrals when all eligible
keys come from the observed prefix. -/
theorem test_correction_local (z z' : Sample r d m)
    (hk : ∀ i, ∀ j ∈ E i, (z' j).1 = (z j).1)
    (hs : S z' = S z) (hv : ∀ i ∈ J, (z' i).2 = (z i).2) : G z' = G z := by
  have hl (i : J) (t : Direction r) : L z' i t = L z i t := by
    have h := Finset.filter_congr (s := E i)
      (p := fun j => ‖W z' j‖^2 ≤ C ∧ τ ≤ ⟪W z' j,t.val⟫_ℝ)
      (q := fun j => ‖W z j‖^2 ≤ C ∧ τ ≤ ⟪W z j,t.val⟫_ℝ)
      (fun j hj => by simp only [hs,hk i j hj])
    exact congrArg (fun s : Finset (Fin m) => if s.card ≤ D then s else ∅) h
  have he (i : J) (t : Direction r) :
      (∑ j ∈ L z' i t, (K z' j).val) = ∑ j ∈ L z i t, (K z j).val := by
    rw [hl i t]
    exact Finset.sum_congr rfl fun j hj => congrArg Subtype.val (hk i j (danger_mem hj).1)
  have h2 (i : J) : (z' i.val).2 = (z i.val).2 := hv i i.property
  unfold listCorrection
  simp only [h2,he]
end CausalEraseGatesRaiseLinearAttentionRecall
