/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.InitialBound

/-!
# A simultaneous probability bound for all initial batches
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d m B D : ℕ} (main : Finset (Fin m)) (block : Fin m → Fin B)
    (C τ δ : ℝ)
local notation "J" => (fun a => Finset.filter (fun j => block j = a) main)
local notation "F" => (fun a b => Finset.filter (fun j => block j ∉ (insert a (singleton b : Finset (Fin B)))) main)

variable [NeZero r] [NeZero d]
local notation "M" => (fun (x : Sample r d m) a b => writesOn (F a b) x)
local notation "K" => (fun (x : Sample r d m) i => Subtype.val (Prod.fst (x i)))
local notation "V" => (fun (x : Sample r d m) i => Subtype.val (Prod.snd (x i)))
local notation "W" => (fun (x : Sample r d m) a b i => Matrix.toEuclideanLin (M x a b) (K x i))
local notation "S" => (fun (x : Sample r d m) i j => V x j ⬝ᵥ (M x (block i) (block j) *ᵥ K x i))
local notation "L" => (fun (x : Sample r d m) a b (i : J b) => dangerList D (Finset.erase (J a) (Subtype.val i))
    (W x a b) C τ (Prod.snd (x (Subtype.val i))))
local notation "O" => (fun (x : Sample r d m) a (i : J a) => dangerList D (singleton (Subtype.val i))
    (fun p => -W x a a p) C δ (Prod.snd (x (Subtype.val i))))
local notation "Y" => (fun (x : Sample r d m) a b => repairBatch (J b)
    (fun i => Finset.erase (J a) (Subtype.val i)) C τ (writesOn (F a b)) D x)
local notation "Z" => (fun (x : Sample r d m) a => repairBatch (J a)
    (fun i => singleton (Subtype.val i)) C δ (fun z => -writesOn (F a a) z) D x)
local notation "G" => (fun (x : Sample r d m) => initialCorrection main block C τ δ D x)

/-- Apply the same numerical bounds in all blocks. The singleton
eligibility test in an own batch costs only one cap probability per key. -/
theorem initial_batches
    {g g' q : ℝ} (ht : 0 < τ) (hg : 0 ≤ g) (htc : 2*C*g ≤ r*τ^2)
    (hδ : 0 < δ) (hg' : 0 ≤ g') (hδc : 2*C*g' ≤ r*δ^2)
    (hτ : (m:ℝ)*exp (-g) ≤ q) (how : exp (-g') ≤ q)
    {N a A R H b c e f : ℝ} (hn : (m:ℝ)*q ≤ N)
    (hp : 0 < a) (ha : 0 ≤ A) (hR : 0 ≤ R) (hq : 0 ≤ q)
    (hb : 0 < b) (hc : 0 < c) (he : 0 < e) (hF : 0 < f)
    (h1 : (D:ℝ) ≤ a/4) (h2 : N*(D:ℝ)^2 ≤ (a/4)^2)
    (h3 : R * D ≤ b/4)
    (h4 : N * (R * D)^2 + (m:ℝ) * (2 * exp (-(r:ℝ)*R^2/2) * (D:ℝ)^2) ≤ (b/4)^2)
    (h5 : (D:ℝ) ≤ c/128)
    (h6 : N * (R * D)^2 + (m:ℝ) * (2 * exp (-(r:ℝ)*R^2/2) * (D:ℝ)^2) ≤ c^2/48)
    (h7 : D*(q*H) ≤ c^2/48)
    (h8 : D*A ≤ e/4) (h9 : N*(D*A)^2 ≤ (e/4)^2)
    (h10 : R * (D*A) ≤ f/4)
    (h11 : N * (R * (D*A))^2 + (m:ℝ) * (2 * exp (-(r:ℝ)*R^2/2) * (D*A)^2) ≤
      (f/4)^2) (s : ℝ) :
    let p₀ := exp (1-s) * exp (5/16)
    let p₁ := (exp (1-s) + (m:ℝ) * (2 * exp (-(r:ℝ)*R^2/2))) * exp (5/16)
    let P := p₀ + (4 * (r + d : ℝ) * exp (-s) + (m*p₁ + (m*p₀ + m*(m*p₁))))
    (sampleLaw r d m).real {x | ¬ (
      (∀ i j, BatchBounds x main (J j) (L x i j) (Y x i j) D A R H
        (a*s) (b*s+2*D) (c*s) (e*s+q+D) (f*s+2*(D*A)+q+D*R)) ∧
      (∀ i, BatchBounds x main (J i) (O x i) (Z x i) D A R H
        (a*s) (b*s+2*D) (c*s) (e*s+q+D) (f*s+2*(D*A)+q+D*R)))} ≤
      B*(B*P) + B*P := by
  let _ := sampleLaw_probability r d m
  intro p₀ p₁ P
  refine failure_pair (failure_all fun i => failure_all fun j => ?_) (failure_all fun i => ?_)
  · refine uniform_batch (J j) (fun l => (J i).erase l.val) (writesOn (F i j))
      (writes_continuous _).measurable
      (omitted_frozen _ _ (initial_omission main block i j)) main
      (fun l => (Finset.erase_subset _ _).trans (Finset.filter_subset _ _))
      ht hg htc ?_ hn hp ha hR hq hb hc he hF h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 s D
    intro k
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le) hτ
    norm_cast
    exact (Finset.card_filter_le _ _).trans (by
      rw [Finset.card_univ,Fintype.card_coe]
      exact (J j).card_le_univ.trans_eq (Fintype.card_fin m))
  have cost (k : Fin m) :
      ((Finset.univ.filter fun l : J i => k ∈ ({l.val} : Finset (Fin m))).card:ℝ) *
        exp (-g') ≤ q := by
    apply le_trans _ how
    apply mul_le_of_le_one_left (exp_pos _).le
    norm_cast
    exact (hit_count (J i) (fun l => {l.val}) k {k} (fun l h =>
      Finset.mem_singleton.mpr (Finset.mem_singleton.mp h).symm)).trans_eq (Finset.card_singleton _)
  have h := uniform_batch (J i) (fun l => {l.val}) (fun z => -writesOn (F i i) z)
    (writes_continuous (r := r) (d := d) _).measurable.neg
    (fun z z' hk hv => congrArg Neg.neg
      (omitted_frozen _ _ (initial_omission main block i i) z z' hk hv)) main
    (fun l => Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp l.property).1)
    hδ hg' hδc cost hn hp ha hR hq hb hc he hF h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 s D
  simp only [map_neg,LinearMap.neg_apply] at h
  exact h

end CausalEraseGatesRaiseLinearAttentionRecall
