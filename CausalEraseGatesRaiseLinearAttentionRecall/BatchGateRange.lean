/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.OldProductAll
public import CausalEraseGatesRaiseLinearAttentionRecall.MainOperator

/-!
# Control of the clipped gates across an entire batch
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d m T : ℕ} [NeZero d] [NeZero r] {s η β : ℝ}
    (H : Sample r d m → Matrix (Fin d) (Fin d) ℝ)
    (J : Finset (Fin m))
    (hh : Measurable H)
    (hH : ∀ x, (H x).IsHermitian) (hf : ∀ x, √(((H x)ᵀ*H x).trace) ≤ η)
    (hu : η ≤ 1/2)
    (hfix : ∀ x y, (∀ i ∉ J, x i = y i) → H x = H y)
    (hT : 0 < T) (hs : 8 ≤ s) (hβ : β = s^2*d*(η/T)) (hb : 2*β ≤ 1)
local notation "k" => (fun (x : Sample r d m) i => Prod.fst (x i))
local notation "v" => (fun (x : Sample r d m) j => Prod.snd (x j))

include hh hH hf hu hfix hT hs hβ hb in
/-- Control every clipped coefficient by resampling just its driving key. -/
theorem batch_gate_range :
    let A := fun x => (1-β/d) • cfc (fun u : ℝ => (1-u)^((1:ℝ)/T)) (H x)
    let K := fun x => 1-A x
    let f := fun x (y : Direction d) =>
      (d:ℝ)*(d+2)/2*(y.val ⬝ᵥ (K x *ᵥ y.val)) - (d:ℝ)/2*(K x).trace
    let b := fun x y => if f x y ∈ Set.Icc (0:ℝ) 1 then f x y else 0
    (sampleLaw r d m).real {x | ¬ ∀ i ∈ J, b x (k x i) ≤ 2*β} ≤
      J.card*(4*exp (-s/4)) := by
  let _ := sampleLaw_probability r d m
  let _ := spherical_probability d
  intro A K f b
  have hm : Measurable K := measurable_const.sub
    (product_root_measurable hh hH (fun x => (hf x).trans hu) β T)
  refine bad_family _ J _ fun i hi => ?_
  have he : Measurable fun x => b x (k x i) := by
    have hm' (p q) : Measurable fun x => K x p q := hm.eval_matrix
    have ht : Measurable fun x => f x (k x i) := by
      simp only [f,mulVec,dotProduct,trace,diag_apply]
      fun_prop
    exact Measurable.ite (ht measurableSet_Icc) ht measurable_const
  refine key_section {i} (MeasurableSet.compl (measurableSet_le he measurable_const))
    (by positivity) fun z => ?_
  have hg := (product_gate (hH z) (hf z) hu hT hs hβ hb).2.2.1
  have hpre := (measurePreserving_eval (fun _ : Fin m => spherical d) i).measure_preimage_le
    {y | 2*β < b z y}
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((ENNReal.toReal_mono (measure_ne_top _ _) hpre).trans hg)
  intro y hy
  let w : Sample r d m := fun t => (if t ∈ ({i} : Finset (Fin m)) then y t else (z t).1, (z t).2)
  have hw : H w = H z := hfix w z (fun t ht => by
    have hti : t ≠ i := fun heq => ht (heq.symm ▸ hi)
    simp [w,hti])
  have hi' : k w i = y i := by simp [w]
  change ¬ b w (k w i) ≤ 2*β at hy
  change 2*β < b z (y i)
  rw [hi'] at hy
  simpa only [b,f,K,A,hw,not_le] using hy
end CausalEraseGatesRaiseLinearAttentionRecall
