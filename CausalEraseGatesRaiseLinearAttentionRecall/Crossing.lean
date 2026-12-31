/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.AverageScore

/-!
# Deterministic reductions to spherical caps in the late window
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real



variable {m : ℕ} {ϑ η a G F β E z : ℝ}

/-- Apply the selection principle again after deleting every qualifying index. -/
theorem many_chosen {s : Finset (Fin m)} (hs : (1-2*ϑ)*m ≤ (s.card:ℝ))
    (p : Fin m → Prop) [DecidablePred p]
    (h : ∀ t ⊆ s, (1-4*ϑ)*m ≤ (t.card:ℝ) → ∃ i ∈ t, p i) :
    2*ϑ*m < ((s.filter p).card:ℝ) := by
  have hc : ((s.filter p).card:ℝ) + (s.filter (fun i => ¬p i)).card = s.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := s) p
  by_contra! hn
  obtain ⟨i,hi,hp⟩ := h _ (Finset.filter_subset (fun i => ¬p i) s) (by linarith)
  exact (Finset.mem_filter.mp hi).2 hp

theorem small_crossing (hm : 0 < m) (ha : 0 < a) (hf : 0 < F)
    (hz : z^2 ≤ a*F^2/m)
    (hb : (max β 0)^2 ≤ (20*a)*E/m-a*F^2/m) :
    0 < E ∧ max β 0 + z ≤ √(45*a*E/m) := by
  have ht : 0 < 20*a*E/m := by
    linarith [sq_nonneg (max β 0),show 0 < a*F^2/m by positivity]
  have he : 0 < E := pos_of_mul_pos_right 
    ((div_pos_iff_of_pos_right (by positivity : (0:ℝ) < m)).mp ht)
    (by positivity)
  refine ⟨he,Real.le_sqrt_of_sq_le ?_⟩
  simp only [div_eq_mul_inv] at hb hz ht ⊢
  linarith [sq_nonneg (max β 0-z)]

theorem large_crossing (hm : 0 < m) (hη : 0 < η) (hu : η ≤ 1/12)
    (hz : (1+1/η)*z^2 ≤ η*G^2/m)
    (hb : (max β 0)^2 ≤ (1+3*η)*E/m-η*G^2/m) :
    η/2*G^2 ≤ E ∧ max β 0 + z ≤ √((1+6*η)*E/m) := by
  have hh : η*G^2 ≤ (1+3*η)*E := (div_le_div_iff_of_pos_right
    (by positivity : (0:ℝ) < m)).mp (by linarith [sq_nonneg (max β 0)])
  have he : 0 ≤ E := nonneg_of_mul_nonneg_right
    ((by positivity : 0 ≤ η*G^2).trans hh) (by positivity)
  refine ⟨by nlinarith,Real.le_sqrt_of_sq_le ?_⟩
  have hy : (max β 0+z)^2 ≤ (1+η)*(max β 0)^2 + (1+1/η)*z^2 := by
    have ht := div_nonneg (sq_nonneg (η*max β 0-z)) hη.le
    field_simp at ht ⊢
    nlinarith
  have hk := mul_le_mul_of_nonneg_right (show (1+η)*(1+3*η) ≤ 1+6*η by nlinarith)
    (by positivity : 0 ≤ E/m)
  have hu₁ := mul_le_mul_of_nonneg_left hb (show 0 ≤ 1+η by positivity)
  have hu₂ : 0 ≤ η^2*G^2/m := by positivity
  simp only [div_eq_mul_inv] at hy hz hk hu₁ hu₂ ⊢
  linarith

end CausalEraseGatesRaiseLinearAttentionRecall
