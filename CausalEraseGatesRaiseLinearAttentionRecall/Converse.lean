/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.UniformUpper

/-!
# The write-only and erase-gated uniform converses
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


theorem upper_limit {ε : ℝ} {r d : ℕ → ℕ}
    (hε : ε ∈ Set.Ioo 0 1) (hd : Tendsto d atTop atTop)
    (hp : ∀ i, (d i:ℝ)^ε ≤ r i ∧ (r i:ℝ) ≤ (d i:ℝ)^(1/ε))
    (erase : Bool) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun t => sSup {p : ℝ | ∃ N : ℕ, 2 ≤ N ∧
      (1+δ)*(if erase then M_up else M_write) (r t) (d t) ≤ N ∧
      p = supRecall erase (r t) (d t) N}) atTop (𝓝 0) := by
  let C t := (if erase then M_up else M_write) (r t) (d t)
  let δ' := min δ 1
  let B i := log ((if erase then min (r i) (d i) else r i : ℕ):ℝ)
  let m i := ⌊(1+δ'/2)*C i⌋₊
  let w i := ⌊Real.exp ((1/2-δ'/16)*B i)⌋₊
  obtain ⟨e,he,h⟩ := uniform_upper_bound (m := m) (w := w) (B := B)
    hε hd hp (lt_min hδ one_pos) (min_le_right _ _) erase (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)
  have dims := growing_dims hε hd hp
  have hex (t : ℕ) : ∃ N : ℕ, 2 ≤ N ∧ (1+δ)*C t ≤ N := by
    obtain ⟨N,hN⟩ := exists_nat_gt ((1+δ)*C t)
    exact ⟨max 2 N,le_max_left _ _,hN.le.trans (by exact_mod_cast le_max_right 2 N)⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
  · filter_upwards [dims] with t ht
    obtain ⟨N,hN,hu⟩ := hex t
    refine (sup_bounds ht.1 ht.2 erase N).1.trans (le_csSup ?_ ⟨N,hN,hu,rfl⟩)
    refine ⟨1,?_⟩
    rintro _ ⟨k,_,_,rfl⟩
    exact (sup_bounds ht.1 ht.2 erase k).2
  filter_upwards [dims,h] with t ht h'
  obtain ⟨N,hN,hu⟩ := hex t
  refine csSup_le ⟨_,N,hN,hu,rfl⟩ ?_
  rintro _ ⟨n,_,hlo,rfl⟩
  apply h' n
  have hc : 0 ≤ C t := by
    have hs := scale_comparisons _ _ ht.1 ht.2
    have hq : 1 < (r t:ℝ)*d t := by
      have hr : 2 ≤ (r t:ℝ) := by exact_mod_cast ht.1
      have hd' : 2 ≤ (d t:ℝ) := by exact_mod_cast ht.2
      nlinarith
    have hl := Real.log_pos hq
    have hw := (show 0 ≤ (r t:ℝ)*d t/(3*log ((r t:ℝ)*d t)) by positivity).trans
      hs.2.2.2.2.2.2.1.le
    unfold C
    split
    · exact hw.trans (hs.1.trans hs.2.1)
    exact hw
  exact (mul_le_mul_of_nonneg_right (show 1+min δ 1 ≤ 1+δ by gcongr; exact min_le_left _ _) hc).trans hlo

end CausalEraseGatesRaiseLinearAttentionRecall
