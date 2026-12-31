/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.OldUnion

/-!
# Simultaneous old-sample estimates for the converse
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

theorem old_regular {r d m : ℕ → ℕ}
    (hr : Tendsto r atTop atTop) (hd : Tendsto d atTop atTop)
    (hm : Tendsto m atTop atTop)
    (hg : Tendsto (fun n => (m n:ℝ)/d n) atTop atTop)
    (hx : Tendsto (fun n => (m n:ℝ)/r n) atTop atTop)
    (hu : Tendsto (fun n => (m n:ℝ)/((r n:ℝ)*d n)) atTop (𝓝 0))
    (hs : Tendsto (fun i => log ((m i:ℝ)+1)/(min (r i) (d i):ℕ)) atTop (𝓝 0))
    {a η ρ : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hη : 0 < η) (hη' : η ≤ 1/12)
    (hρ : 0 < ρ) :
    ∃ (ϑ H κ c : ℝ) (q : ℕ) (A : ∀ i, Set (Sample (r i) (d i) (m i))),
      0 < ϑ ∧ ϑ ≤ 1/200 ∧ 0 ≤ H ∧ H ≤ η*√a/8 ∧ 0 < κ ∧ κ ≤ 1 ∧
      0 < c ∧ c^2 ≤ ρ^2*η*a*κ/4 ∧ 0 < q ∧
      Tendsto (fun i => (sampleLaw (r i) (d i) (m i)).real (A i)) atTop (𝓝 0) ∧
      ∀ i, ∀ z ∉ A i,
        let y := fun j => (z j).1
        let x := fun j => (z j).2
        (y,x) ∉ flatFailure (r i) (d i) (m i) (2/√ϑ/√a) H κ ∧
        (∀ v : Direction (r i), projectionEnergy x Finset.univ v.val ≤ 2*m i) ∧
        (∀ v : Direction (d i), projectionEnergy y Finset.univ v.val ≤ 2*m i) ∧
        (∀ s : Finset (Fin (m i)), (1-4*ϑ)*m i ≤ (s.card:ℝ) →
          ∀ v : Direction (d i), (1-η)*m i ≤ projectionEnergy y s v.val) ∧
        ∀ (f : Fin (m i) → Fin (m i/q+1))
          (Y : EuclideanSpace ℝ (Fin (min (r i) (d i))) →L[ℝ] EuclideanSpace ℝ (Fin (d i))),
          ‖Y‖ ≤ 1 → ∀ v : Fin (m i/q+1) → EuclideanSpace ℝ (Fin (min (r i) (d i))), ‖v‖ ≤ 1 →
          ∑ j, ⟪Y (v (f j)),(y j).val⟫_ℝ ≤ 4*(m i*(ϑ*c/16*√(((min (r i) (d i):ℕ):ℝ)/d i))) := by
  have he : η ∈ Set.Ioo (0:ℝ) 1 := ⟨hη,by linarith⟩
  obtain ⟨b,hb,hb'⟩ := covariance_limit hg he
  obtain ⟨b',_,hv'⟩ := covariance_limit hx he
  let ϑ := min (1/200) (b/4)
  have ht : 0 < ϑ := lt_min (by norm_num) (by positivity)
  have ht' : ϑ ≤ 1/200 := min_le_left _ _
  have ha'' : √a ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num,by simpa⟩
  have hT : 1 ≤ 2/√ϑ/√a := by
    rw [le_div_iff₀ (by positivity),one_mul]
    refine ha''.trans ((le_div_iff₀ (by positivity)).mpr ?_)
    rw [one_mul]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have hH : η*√a/8 ∈ Set.Ioo (0:ℝ) (1/2) := ⟨by positivity,by nlinarith⟩
  obtain ⟨K,hK,hf⟩ := flat_limit hr hd hg hu hT hH
  let κ := min K 1
  have hk : 0 < κ := lt_min hK zero_lt_one
  let c := √(ρ^2*η*a*κ/4)
  have hc : 0 < c := by unfold c; positivity
  let n i := min (r i) (d i)
  have hn : Tendsto n atTop atTop := tendsto_atTop.2 fun j =>
    ((hr.eventually_ge_atTop j).and (hd.eventually_ge_atTop j)).mono fun _ h => le_min h.1 h.2
  obtain ⟨q,hq,hq'⟩ := block_limit hn hd hm hg hs (by positivity : 0 < ϑ*c/16)
  let C (i) := {y : Fin (m i) → Direction (d i) | ¬ ∀ x : Direction (d i),
    projectionEnergy y Finset.univ x.val ≤ 2*m i ∧
    ∀ s : Finset (Fin (m i)), (1-b)*m i ≤ s.card → (1-η)*m i ≤ projectionEnergy y s x.val}
  let D (i) := {y : Fin (m i) → Direction (d i) | ∃ (f : Fin (m i) → Fin (m i/q+1))
      (X : EuclideanSpace ℝ (Fin (n i)) →L[ℝ] EuclideanSpace ℝ (Fin (d i))),
      ‖X‖ ≤ 1 ∧ ∃ v : Fin (m i/q+1) → EuclideanSpace ℝ (Fin (n i)), ‖v‖ ≤ 1 ∧
      4*(m i*(ϑ*c/16*√((n i:ℝ)/d i))) < ∑ j, ⟪X (v (f j)),(y j).val⟫_ℝ}
  let E (i) := {y : Fin (m i) → Direction (r i) | ¬ ∀ x : Direction (r i),
    projectionEnergy y Finset.univ x.val ≤ 2*m i ∧
    ∀ s : Finset (Fin (m i)), (1-b')*m i ≤ s.card → (1-η)*m i ≤ projectionEnergy y s x.val}
  let B (i) := {z : Sample (r i) (d i) (m i) |
    ((fun j => (z j).1),fun j => (z j).2) ∈ flatFailure (r i) (d i) (m i) (2/√ϑ/√a) (η*√a/8) K}
  let A (i) := {z : Sample (r i) (d i) (m i) | z ∈ B i ∨ (fun j => (z j).1) ∈ C i ∨
      (fun j => (z j).1) ∈ D i ∨ (fun j => (z j).2) ∈ E i}
  refine ⟨ϑ,_,κ,c,q,A,ht,ht',hH.1.le,le_rfl,hk,min_le_right _ _,hc,
    (Real.sq_sqrt (by positivity)).le,hq,?_,?_⟩
  · have hh := hf.add (hb'.add (hq'.add hv'))
    simp only [zero_add] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [hr.eventually_gt_atTop 0,hd.eventually_gt_atTop 0] with i hr' hd'
    let _ : NeZero (r i) := ⟨hr'.ne'⟩
    let _ : NeZero (d i) := ⟨hd'.ne'⟩
    exact old_union (B i) (C i) (D i) (E i)
  intro i z hz
  simp only [A,Set.mem_ofPred_eq,not_or] at hz
  obtain ⟨hB,hC,hD,hE⟩ := hz
  simp only [C,E,Set.mem_ofPred_eq,not_not] at hC hE
  refine ⟨?_,fun v => (hE v).1,fun v => (hC v).1,?_,?_⟩
  · rintro (ha₁ | ⟨l,hl,hx'⟩)
    · exact hB (.inl ha₁)
    exact hB (.inr ⟨l,hl.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)),hx'⟩)
  · intro s hcard v
    exact (hC v).2 s ((mul_le_mul_of_nonneg_right
      (by linarith [show ϑ ≤ b/4 from min_le_right _ _] : 1-b ≤ 1-4*ϑ) (by positivity)).trans hcard)
  intro f Y hY v hv
  exact le_of_not_gt fun hh => hD ⟨f,Y,hY,v,hv,hh⟩

end CausalEraseGatesRaiseLinearAttentionRecall
