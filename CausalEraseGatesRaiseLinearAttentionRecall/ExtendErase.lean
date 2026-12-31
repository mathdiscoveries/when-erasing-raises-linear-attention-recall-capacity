/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.ExtendWrite
public import CausalEraseGatesRaiseLinearAttentionRecall.EraseCorrection
public import CausalEraseGatesRaiseLinearAttentionRecall.ProductMeasurable

/-!
# Adjoining the quadratic erase repair to an admissible prefix
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
variable {r d m D : ℕ} {g : Schedule r d m} {p l a : List (Fin m)}
    (hg : Admissible true g) (hpl : ∀ i ∈ l, ∀ j ∈ p, j < i)
    (ha : a ⊆ p) {I J : Finset (Fin m)} (hI : I ⊆ p.toFinset) (hJ : J ⊆ p.toFinset)
    (C τ : ℝ)

include hpl ha hI hJ in
theorem erase_history (i : Fin m) (hi : i ∈ l) (x y : Sample r d m)
    (h : ∀ j, j < i → x j = y j) :
    let S := fun z => advance g a z 0
    let M := fun z => advance g p z 0
    eraseCorrection I J C τ S M D x = eraseCorrection I J C τ S M D y := by
  intro S M
  exact erase_correction_local I J C τ S M D x y
    (fun j hj => h j (hpl i hi j (List.mem_toFinset.mp (hI hj))))
    (fun j hj => h j (hpl i hi j (List.mem_toFinset.mp (hJ hj))))
    (past_history hpl ha i hi x y h) (past_history hpl (List.Subset.refl p) i hi x y h)

include hg hpl ha hI hJ in
theorem extend_erase [NeZero d] {η : ℝ} (hη : η ∈ Set.Icc (0:ℝ) (1/2)) (β : ℝ) (D : ℕ) :
    let S := fun z => advance g a z 0
    let M := fun z => advance g p z 0
    let H := fun x => repairCut η (eraseCorrection I J C τ S M D x)
    let K := fun x => 1-(1-β/d) • cfc (fun u : ℝ => (1-u)^((1:ℝ)/l.length)) (H x)
    let f := fun (x : Sample r d m) i =>
      (d:ℝ)*(d+2)/2*((x i).1.val ⬝ᵥ (K x *ᵥ (x i).1.val)) - (d:ℝ)/2*(K x).trace
    let b := fun x i => if f x i ∈ Set.Icc (0:ℝ) 1 then f x i else 0
    ∃ u : Schedule r d m, Admissible true u ∧ (∀ i ∈ p, u i = g i) ∧
      (∀ i ∈ l, ∀ x, u i (fun j => x j.val) = (b x i,4)) ∧
      ∀ x, advance u (p ++ l) x 0 = l.foldl (fun R i =>
        R * (1 - b x i • vecMulVec (x i).1.val (x i).1.val) +
        (4:ℝ) • vecMulVec (x i).2.val (x i).1.val) (M x) := by
  intro S M H K f b
  have hs : Measurable S := advance_measurable g a hg _ measurable_const
  have hm : Measurable M := advance_measurable g p hg _ measurable_const
  have hh : Measurable H := cut_measurable (erase_correction_measurable I J C τ S M D hs hm)
  have hk : Measurable K := measurable_const.sub (product_root_measurable hh
    (fun x => cut_symmetric (erase_correction_symmetric I J C τ S M D x))
    (fun x => (cut_size hη.1).trans hη.2) β l.length)
  have hk' (i) (hi : i ∈ l) (x y) (h : ∀ j, j < i → x j = y j) : K x = K y := by
    have he := erase_history (g := g) (D := D) hpl ha hI hJ C τ i hi x y h
    simp only [K,H,S,M,he]
  obtain ⟨v,hv,hb,hu⟩ := erase_schedule l K hk hk'
  obtain ⟨u,had,hp,he,hs'⟩ := advance_join g p hg l v hv
    (fun i hi hi' => lt_irrefl i (hpl i hi i hi'))
  refine ⟨u,had,hp,fun i hi x => ?_,fun x => ?_⟩
  · rw [he i hi]; exact hb i hi x
  rw [hs',hu]

end CausalEraseGatesRaiseLinearAttentionRecall
