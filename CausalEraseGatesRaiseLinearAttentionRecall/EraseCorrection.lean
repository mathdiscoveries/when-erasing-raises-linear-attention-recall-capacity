/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.EraseRepair
public import CausalEraseGatesRaiseLinearAttentionRecall.TestLocal

/-!
# Formation of the symmetric repair from the preceding batch
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d m : ℕ} (I J : Finset (Fin m)) (C τ : ℝ)
    (S M : Sample r d m → Matrix (Fin r) (Fin d) ℝ) (D : ℕ)
local notation "W" => (fun (x : Sample r d m) i =>
  Matrix.toEuclideanLin (S x) (Subtype.val (Prod.fst (x i))))
local notation "L" => (fun x j => dangerList D I (W x) C τ (Prod.snd (x j)))
local notation "B" => (fun x => Finset.filter (fun p => Prod.fst p ∈ L x (Prod.snd p)) (Finset.product I J))
local notation "u" => (fun (x : Sample r d m) j =>
  Matrix.toEuclideanLin (Matrix.transpose (M x)) (Subtype.val (Prod.snd (x j))))
local notation "y" => (fun x j => (2/‖u x j‖^2 : ℝ) • u x j)
local notation "G" => (fun x => ∑ p ∈ B x, vecMulVec (WithLp.ofLp (y x (Prod.snd p)))
  (WithLp.ofLp (Subtype.val (Prod.fst (x (Prod.fst p))))))

/-- The erase repair before truncation. Test main keys against values
in J using the state S before J, then normalize with the state M after J.
Real division at zero gives a zero contribution for a zero row. -/
@[expose] noncomputable def eraseCorrection (x : Sample r d m) := G x + (G x)ᵀ

theorem erase_correction_symmetric (x : Sample r d m) :
    (eraseCorrection I J C τ S M D x).IsHermitian :=
  erase_symmetric (B x) (fun i => (x i).1) (y x)

theorem erase_correction_local (x z : Sample r d m)
    (hi : ∀ i ∈ I, x i = z i) (hj : ∀ j ∈ J, x j = z j)
    (hs : S x = S z) (hm : M x = M z) :
    eraseCorrection I J C τ S M D x = eraseCorrection I J C τ S M D z := by
  have hl (j) (h : j ∈ J) : L x j = L z j := by
    have he := Finset.filter_congr (s := I)
      (p := fun i => ‖W x i‖^2 ≤ C ∧ τ ≤ ⟪W x i,(x j).2.val⟫_ℝ)
      (q := fun i => ‖W z i‖^2 ≤ C ∧ τ ≤ ⟪W z i,(z j).2.val⟫_ℝ)
      (fun i ht => by simp only [hs,hi i ht,hj j h])
    exact congrArg (fun s : Finset (Fin m) => if s.card ≤ D then s else ∅) he
  have hb : B x = B z := Finset.filter_congr fun p hp => by
    rw [hl _ (Finset.mem_product.mp hp).2]
  have hg : G x = G z := by
    dsimp only
    refine Finset.sum_congr hb fun p hp => ?_
    obtain ⟨ht,hr⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    simp only [hi _ ht,hj _ hr,hm]
  exact congrArg (fun A => A + Aᵀ) hg

theorem erase_correction_measurable (hs : Measurable S) (hm : Measurable M) :
    Measurable (eraseCorrection I J C τ S M D) := by
  have hu (j) : Measurable fun x => u x j :=
    repair_eval_measurable (transpose_measurable hm) (by fun_prop)
  have hy (j) : Measurable fun x => y x j :=
    (measurable_const.div ((hu j).norm.pow_const 2)).smul (hu j)
  have hg : Measurable G := by
    simp only [Finset.sum_filter]
    refine Finset.measurable_fun_sum _ fun p _ => Measurable.ite ?_ ?_ measurable_const
    · exact danger_measurable D I (w := W) (v := fun x => (x p.2).2)
        (fun i => repair_eval_measurable hs (by fun_prop)) (by fun_prop) C τ p.1
    · refine Measurable.of_eval_matrix _ fun i j => ?_
      have ht := hy p.2
      change Measurable fun x => y x p.2 i * (x p.1).1.val j
      exact (show Measurable fun x => y x p.2 i by fun_prop).mul (key_coord p.1 j)
  exact hg.add (transpose_measurable hg)
end CausalEraseGatesRaiseLinearAttentionRecall
