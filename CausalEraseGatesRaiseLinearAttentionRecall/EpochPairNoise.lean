/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.WeightedSection
public import CausalEraseGatesRaiseLinearAttentionRecall.WeightedScore
public import CausalEraseGatesRaiseLinearAttentionRecall.BatchAll

/-!
# Simultaneous write estimates omitting both tested indices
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

include hm hf in
theorem epoch_pair_noise (hb : ∀ x z, |W x z| ≤ B) (hr : 0 ≤ R)
    (ht : ∀ x, (μ).real {z | R < |W x z|} ≤ p) (hp : 0 ≤ p) (ha : 0 < a)
    {A L : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) (hu : R*A*L ≤ a/4)
    (hv : J.card * (R*A*L)^2 +
      J.card * ((p+(2*exp (-(d:ℝ)*A^2/2)+2*exp (-(r:ℝ)*L^2/2))) * B^2) ≤ (a/4)^2) (s : ℝ) :
    (sampleLaw r d m).real {x | ¬ ∀ i j,
      |⟪(V x j).val,(N ((J.erase i).erase j) x).toEuclideanLin (K x i).val⟫_ℝ| < a*s} ≤
      m*(m*((exp (1-s) + J.card*(p+(2*exp (-(d:ℝ)*A^2/2)+2*exp (-(r:ℝ)*L^2/2)))) *
        exp (5/16))) := by
  let _ := sampleLaw_probability r d m
  apply failure_all
  intro i
  apply failure_all
  intro j
  let I := (J.erase i).erase j
  have hi : I ⊆ J := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hc : (Fintype.card I:ℝ) ≤ J.card := by
    rw [Fintype.card_coe]
    exact_mod_cast Finset.card_le_card hi
  refine weighted_section (c := c) (T := T) J G hm hf I hi
    (fun x Z => |⟪(V x j).val,Z.toEuclideanLin (K x i).val⟫_ℝ|) ?_ ?_ (by positivity) ?_
  · intro x y he
    have h₁ := he i (by simp [I])
    have h₂ := he j (by simp [I])
    simp only [h₁,h₂]
  · intro H hH
    have h := repair_eval_measurable hH (show Measurable fun x => K x i by fun_prop)
    have he : Continuous (fun z : Direction r × EuclideanSpace ℝ (Fin r) =>
        |⟪z.1.val,z.2⟫_ℝ|) := by fun_prop
    have htst := he.measurable.comp ((show Measurable fun x => V x j by fun_prop).prodMk h)
    simp only [Function.comp_def] at htst
    exact htst
  intro x
  refine (weighted_score (ι := ↥I) (G x) (hb x) hr (ht x) hp ha (K x i) (V x j)
    hA hL hu ?_ s).trans ?_
  · refine le_trans ?_ hv
    gcongr
  gcongr
end CausalEraseGatesRaiseLinearAttentionRecall
