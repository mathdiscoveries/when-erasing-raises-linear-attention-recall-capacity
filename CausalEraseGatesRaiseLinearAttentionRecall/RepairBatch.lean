/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.TestLocal
public import CausalEraseGatesRaiseLinearAttentionRecall.WritesOn

/-!
# Centered threshold lists over a batch of observed values
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d m D : ℕ} (J : Finset (Fin m)) (E : J → Finset (Fin m))
    (C τ : ℝ) (S : Sample r d m → Matrix (Fin r) (Fin d) ℝ)

/-- One centered repair batch. E gives the eligible keys for each value
index in J. S is the matrix used for testing, with its sign already
chosen for the upper or lower tail. -/
@[expose] noncomputable def repairBatch (D : ℕ) (x : Sample r d m) :=
  listCorrection (fun j => (x j).1)
    (fun i : J => dangerList D (E i) (fun j => (S x).toEuclideanLin (x j).1.val) C τ)
    (fun i => (x i.val).2)

theorem repair_batch_measurable [NeZero r] (hS : Measurable S) :
    Measurable (repairBatch J E C τ S D) :=
  test_correction_measurable J E S hS

theorem repair_batch_local (I : Finset (Fin m)) (hj : J ⊆ I) (he : ∀ i, E i ⊆ I)
    (x y : Sample r d m) (h : ∀ i ∈ I, x i = y i) (hs : S x = S y) :
    repairBatch J E C τ S D x = repairBatch J E C τ S D y :=
  test_correction_local J E S y x (fun i j hji => congrArg Prod.fst (h j (he i hji)))
    hs (fun i hi => congrArg Prod.snd (h i (hj hi)))

/-- Omitting the batch makes the same test matrix available for every
realization of the values in the batch. -/
theorem omitted_frozen (I : Finset (Fin m)) (hi : Disjoint I J)
    (z z' : Sample r d m) (hk : ∀ i, (z' i).1 = (z i).1)
    (hv : ∀ i ∉ J, (z' i).2 = (z i).2) : writesOn I z' = writesOn I z := by
  exact Finset.sum_congr rfl fun i h => by
    rw [hk i,hv i (Finset.disjoint_left.mp hi h)]

theorem omitted_local (I : Finset (Fin m)) (hI : I ⊆ J)
    (x y : Sample r d m) (h : ∀ i ∈ J, x i = y i) : writesOn I x = writesOn I y :=
  Finset.sum_congr rfl fun i hi => by rw [h i (hI hi)]
end CausalEraseGatesRaiseLinearAttentionRecall
