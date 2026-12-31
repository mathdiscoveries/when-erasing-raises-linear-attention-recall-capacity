/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.WeightedSection
public import CausalEraseGatesRaiseLinearAttentionRecall.GateTail
public import CausalEraseGatesRaiseLinearAttentionRecall.LatePair

/-!
# Range of every weight in a single batch
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d m : ℕ} [NeZero r] [NeZero d] (J : Finset (Fin m))
  (G : Sample r d m → Matrix (Fin r) (Fin d) ℝ)
  (hm : Measurable G) (hf : ∀ x y, (∀ i, i ∉ J → x i = y i) → G x = G y)
  {c T R B p a : ℝ}
local notation "Ω" => Direction d × Direction r
local notation "μ" => (Measure.prod (spherical d) (spherical r))
local notation "W" => (fun x (z : Ω) => c - (r:ℝ)*d/T *
  (WithLp.ofLp (Subtype.val (Prod.snd z)) ⬝ᵥ (G x *ᵥ WithLp.ofLp (Subtype.val (Prod.fst z)))))
local notation "Y" => (fun x (z : Ω) => W x z • vecMulVec
  (WithLp.ofLp (Subtype.val (Prod.snd z))) (WithLp.ofLp (Subtype.val (Prod.fst z))))
local notation "N" => (fun (I : Finset (Fin m)) (x : Sample r d m) =>
  (∑ i ∈ I, Y x (x i)) + ((Finset.card I:ℝ)/T) • G x)
local notation "K" => (fun (x : Sample r d m) i => Prod.fst (x i))
local notation "V" => (fun (x : Sample r d m) i => Prod.snd (x i))

set_option maxHeartbeats 500000 in
include hm hf in
theorem epoch_range (hp : 0 ≤ p)
    (ht : ∀ x, (μ).real {z | W x z ∉ Set.Icc 4 R} ≤ p) :
    (sampleLaw r d m).real {x | ¬ ∀ i ∈ J, W x (x i) ∈ Set.Icc 4 R} ≤ J.card*p := by
  let _ := spherical_probability r
  let _ := spherical_probability d
  let _ := sampleLaw_probability r d m
  refine bad_family (sampleLaw r d m) J (fun x i => W x (x i) ∈ Set.Icc 4 R) fun i hi => ?_
  have hw : Continuous (fun z : Matrix (Fin r) (Fin d) ℝ × Ω =>
      c - (r:ℝ)*d/T * (z.2.2.val ⬝ᵥ (z.1 *ᵥ z.2.1.val))) := by
    simp only [dotProduct,mulVec]
    fun_prop
  have hme := hw.measurable.comp (hm.prodMk (show Measurable fun x : Sample r d m => x i by fun_prop))
  simp only [Function.comp_def] at hme
  have hs : (sampleLaw r d m).real {x | (∑ t ∈ ({i} : Finset (Fin m)), W x (x t)) ∉
      Set.Icc 4 R} ≤ p := by
    refine sum_section μ {i} W ?_ (fun _ v => v ∉ Set.Icc 4 R) (fun _ _ _ => rfl) ?_ hp ?_
    · intro x y he
      simp only [hf x y (fun j hj => he j (by rintro h; exact hj (Finset.mem_singleton.mp h ▸ hi)))]
    · simp only [Finset.sum_singleton]
      exact (hme measurableSet_Icc).compl
    intro x
    let t : ↥({i} : Finset (Fin m)) := ⟨i,Finset.mem_singleton_self _⟩
    have hs : (Finset.univ : Finset ↥({i} : Finset (Fin m))) = {t} := by
      ext j
      simp only [Finset.mem_univ,Finset.mem_singleton,true_iff]
      exact Subtype.ext (Finset.mem_singleton.mp j.property)
    rw [hs]
    simp only [Finset.sum_singleton]
    exact (ENNReal.toReal_mono (measure_ne_top _ _)
      ((measurePreserving_eval (fun _ : ↥({i} : Finset (Fin m)) => μ) t).measure_preimage_le
        {z | W x z ∉ Set.Icc 4 R})).trans (ht x)
  simpa only [Finset.sum_singleton] using hs

theorem epoch_weight_bounds {Γ s : ℝ} (hs : 0 ≤ s) (hT : 0 < T)
    (hΓ : ∀ x, √(((G x)ᵀ*G x).trace) ≤ Γ)
    (hc : c = 4 + s*(√((r:ℝ)*d)*Γ/T))
    (hr : 4 + 2*s*(√((r:ℝ)*d)*Γ/T) ≤ R)
    (hb : |c| + |(r:ℝ)*d/T| * Γ ≤ B)
    (hp : 2 * (√2 * exp (-(s/√2))) ≤ p) :
    (∀ x z, |W x z| ≤ B) ∧ ∀ x, (μ).real {z | W x z ∉ Set.Icc 4 R} ≤ p := by
  let _ := spherical_probability r
  let _ := spherical_probability d
  refine ⟨fun x z => (weight_absolute (G x) (hΓ x) z).trans hb,fun x => ?_⟩
  subst c
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((write_range (G x) hs hT (hΓ x)).trans hp)
  intro z hz h
  exact hz ⟨h.1,h.2.trans hr⟩
end CausalEraseGatesRaiseLinearAttentionRecall
