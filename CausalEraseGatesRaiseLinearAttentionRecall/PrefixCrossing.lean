/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.WindowFit
public import CausalEraseGatesRaiseLinearAttentionRecall.States

/-!
# Crossings between the first items and the final window for a causal prefix
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real



open MeasureTheory Matrix
open scoped InnerProductSpace RealInnerProductSpace Matrix.Norms.Frobenius

theorem prefix_crossing {ε δ : ℝ} {r d m w : ℕ → ℕ} {B : ℕ → ℝ}
    (hε : ε ∈ Set.Ioo 0 1) (hd : Tendsto d atTop atTop)
    (hp : ∀ i, (d i:ℝ)^ε ≤ r i ∧ (r i:ℝ) ≤ (d i:ℝ)^(1/ε))
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (erase : Bool) (hB : ∀ i, B i = log ((if erase then min (r i) (d i) else r i : ℕ):ℝ))
    (hm : ∀ i, m i = ⌊(1+δ/2)*(if erase then M_up else M_write) (r i) (d i)⌋₊)
    (hw : ∀ i, w i = ⌊Real.exp ((1/2-δ/16)*B i)⌋₊) :
    ∃ (ϑ γ : ℝ) (e : ℕ → ℝ), 0 < ϑ ∧ ϑ ≤ 1/200 ∧ 0 < γ ∧ Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ t in atTop, ∀ (N : ℕ), (1+δ)*(if erase then M_up else M_write) (r t) (d t) ≤ N →
      m t + w t ≤ N ∧ ∀ (S : Sample (r t) (d t) N → Matrix (Fin (r t)) (Fin (d t)) ℝ),
      (∀ i j, Measurable fun z => S z i j) →
      (∀ z x : Sample (r t) (d t) N, (∀ i : Fin N, i.val < N - w t → z i = x i) → S z = S x) →
      (sampleLaw (r t) (d t) N).real {z : Sample (r t) (d t) N | 0 < ‖S z‖ ∧ ¬ ∃ i : Fin N, i.val < m t ∧
      |(z i).2.val ⬝ᵥ (S z *ᵥ (z i).1.val)| ≤ 2/√ϑ*‖S z‖/√(m t) ∧
      ((r t):ℝ)*(∑ b, ((S z)ᵀ *ᵥ (z i).2.val) b ^ 2) ≤ 2*‖S z‖^2/ϑ ∧
      ∃ j : Fin N, N - w t ≤ j.val ∧ 0 ≤ ⟪(z i).1.val,(z j).1.val⟫_ℝ ∧
        (z i).2.val ⬝ᵥ (S z *ᵥ (z i).1.val) + γ*√(log (((r t):ℝ)*(d t))/(((r t):ℝ)*(d t)))*‖S z‖ ≤
          (z j).2.val ⬝ᵥ (S z *ᵥ (z i).1.val)} ≤ e t := by
  obtain ⟨ϑ,γ,e,hϑ,hϑ',hγ,he,h⟩ := crossing_limit hε hd hp hδ hδ' erase hB hm hw
  refine ⟨ϑ,γ,e,hϑ,hϑ',hγ,he,?_⟩
  have hfit := window_fit hε hd hp hδ hδ' erase hB hm hw
  have hk : 0 < ε/(1+ε) := by have := hε.1; positivity
  have hsize := window_growth (Q := fun t => (r t:ℝ)*d t) (L := fun t => log ((r t:ℝ)*d t))
    hε hd hp hδ hδ' rfl hk (fun _ => rfl) (fun _ => rfl) erase hB hm hw
  filter_upwards [h,hfit,hsize,growing_dims hε hd hp] with t ht hfit' hs dims
  intro N hN
  have hsep := hfit' N hN
  refine ⟨hsep,?_⟩
  intro S hS hst
  have hw' := hs.2.1
  let a : Fin N := ⟨N-w t,by omega⟩
  let J := Finset.Ici a
  have hmem (i : Fin N) (h : i ∈ J) : N-w t ≤ i.val := show a ≤ i from Finset.mem_Ici.mp h
  let f : Fin (m t) → Fin N := Fin.castLE (by omega)
  have hf : Function.Injective f := fun _ _ h => Fin.ext (congrArg (fun i : Fin N => i.val) h)
  have hj : ∀ i, f i ∉ J := by
    intro i hi
    have hi' : N-w t ≤ i.val := hmem _ hi
    omega
  have hc : J.card = w t := by rw [Fin.card_Ici]; change N-(N-w t) = _; omega
  have hs' (z x : Sample (r t) (d t) N) : S (fun i => if i ∈ J then x i else z i) = S z := by
    apply hst
    intro i hi
    exact ite_eq_right (show i ∉ J from fun h' => hi.not_ge (hmem _ h'))
  have : NeZero (r t) := ⟨by have := dims.1; omega⟩
  have : NeZero (d t) := ⟨by have := dims.2; omega⟩
  let _ := sampleLaw_probability (r t) (d t) N
  refine le_trans (measureReal_mono ?_) (ht f J S hf hj hc hS hs')
  intro z hz
  refine ⟨hz.1,?_⟩
  rintro ⟨i,hi,hi',j,hj',hk',hv⟩
  exact hz.2 ⟨f i,i.isLt,hi,hi',j,hmem _ hj',hk',hv⟩

end CausalEraseGatesRaiseLinearAttentionRecall
