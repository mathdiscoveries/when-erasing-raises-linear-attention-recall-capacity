/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.LaterFinite

/-!
# Fresh column and transpose readouts at an epoch boundary
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d m : ℕ} [NeZero r] [NeZero d]
    (J : Finset (Fin m)) (S : Sample r d m → Matrix (Fin r) (Fin d) ℝ)
    (hm : Measurable S)
    (hf : ∀ x y, (∀ i, i ∉ J → x i = y i) → S x = S y)
    {a b C : ℝ}
local notation "K" => (fun (x : Sample r d m) j => Subtype.val (Prod.fst (x j)))
local notation "V" => (fun (x : Sample r d m) j => Subtype.val (Prod.snd (x j)))
local notation "W" => (fun (x : Sample r d m) i => Matrix.toEuclideanLin (S x) (K x i))
local notation "U" => (fun (x : Sample r d m) i => Matrix.toEuclideanLin (Matrix.transpose (S x)) (V x i))
local notation "F" => (fun (x : Sample r d m) => Matrix.trace (Matrix.transpose (S x)*S x))

omit [NeZero r] [NeZero d] in
theorem epoch_fixed {α : Type} {T : Sample r d m → α}
    (hT : ∀ x y, (∀ i, i ∉ J → x i = y i) → T x = T y)
    {j} (hj : j ∈ J) (x y) (h : ∀ i, i ≠ j → x i = y i) : T x = T y :=
  hT x y fun i hi => h i (fun e => hi (e.symm ▸ hj))

include hm hf in
/-- Both parts of the fresh image estimate on J (column and transpose readouts)
needed in (3.7) and in the epoch dynamics of Sections 3.6 and 3.7. -/
theorem epoch_images {s : ℝ} (hs : 0 ≤ s) :
    (sampleLaw r d m).real {x | ¬ ∀ i ∈ J,
      ‖W x i‖^2 ≤ F x / d + s*(‖S x‖*√(F x))/d ∧
      ‖U x i‖^2 ≤ F x / r + s*(‖S x‖*√(F x))/r} ≤
      J.card * (4 * exp (-s/4) + 4 * exp (-s/4)) := by
  let _ := spherical_probability r
  let _ := spherical_probability d
  let _ := sampleLaw_probability r d m
  apply bad_family
  intro i hi
  have h₁ := measurable_fresh_image i S hm (epoch_fixed J hf hi)
    Prod.fst continuous_fst measurePreserving_fst hs
  have h₂ := measurable_fresh_image i (fun x => (S x)ᵀ) (transpose_measurable hm)
    (fun x y h => congrArg transpose (epoch_fixed J hf hi x y h))
    Prod.snd continuous_snd measurePreserving_snd hs
  have he (x) : (S x * (S x)ᵀ).trace = F x := trace_mul_comm _ _
  simp only [transpose_transpose,he,transpose_norm] at h₂
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add h₁ h₂))
  intro x hx
  by_contra h
  simp only [Set.mem_union,Set.mem_ofPred_eq,readout_energy,not_or,not_lt] at h
  exact hx ⟨sub_le_iff_le_add'.mp (le_trans (le_abs_self _) h.1),
    sub_le_iff_le_add'.mp (le_trans (le_abs_self _) h.2)⟩

include hm hf in
/-- Querying with a fresh key also covers the diagonal. -/
theorem epoch_key {i} (hi : i ∈ J) (j : Fin m) (ha : 0 < a) (he : 2*b ≤ (d:ℝ)*a^2) :
    (sampleLaw r d m).real {x | ¬ |⟪V x j,W x i⟫_ℝ| ≤ a*‖U x j‖} ≤ 2*exp (-b) := by
  let _ := sampleLaw_probability r d m
  have hh := late_score (S := S) (L := b/20) j i (fun _ _ => by fun_prop)
    (epoch_fixed J hf hi) ha (by linarith)
  rw [show 20*(b/20) = b by ring] at hh
  simp only [readout_energy,Real.sqrt_sq (norm_nonneg _),score_inner] at hh
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) hh
  intro x hx
  simp only [Set.mem_ofPred_eq,not_le] at hx ⊢
  rwa [real_inner_comm]

end CausalEraseGatesRaiseLinearAttentionRecall
