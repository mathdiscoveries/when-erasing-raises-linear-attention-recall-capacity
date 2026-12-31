/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.InitialScales
public import CausalEraseGatesRaiseLinearAttentionRecall.Persistence

/-!
# A large old subset with bounded initial readouts even for a zero prefix
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open MeasureTheory Matrix
open scoped InnerProductSpace RealInnerProductSpace Matrix.Norms.Frobenius
variable {r d m N : ℕ} [NeZero r] [NeZero d] {f : Fin m → Fin N}
variable {n : ℕ} {L A R C U ϑ θ H κ G τ c γ : ℝ}
    {I J : Finset (Fin N)} {S : Sample r d N → Matrix (Fin r) (Fin d) ℝ}

theorem retained (z : Sample r d N)
    (hL : 1 ≤ L) (ha : (d:ℝ)*A^2 = 40*L)
    (hm : 0 < m) (hm' : (r:ℝ)*d/m ≤ 3*L)
    (hθ : 0 < θ) (hθ' : θ ≤ 1/200) (hC : 80 ≤ θ*C^2) (hH : H ≤ 1/2)
    (hu : 0 ≤ U) (he : (r:ℝ)*d*U^2 = C^2*L^2*‖S z‖^2)
    (hflat : ((fun i => (z (f i)).1),fun i => (z (f i)).2) ∉ flatFailure r d m (2/√θ) H κ)
    (hx : ∀ v : Direction r, projectionEnergy (fun i => (z (f i)).2) Finset.univ v.val ≤ 2*m) :
    ∃ s : Finset (Fin m), (1-1/100)*(m:ℝ) ≤ s.card ∧ ∀ i ∈ s,
      |(z (f i)).2.val ⬝ᵥ (S z *ᵥ (z (f i)).1.val)| ≤ U ∧
      A*√(∑ b, ((S z)ᵀ *ᵥ (z (f i)).2.val) b ^ 2) ≤ U := by
  by_cases hz : S z = 0
  · refine ⟨Finset.univ,?_,?_⟩
    · simp only [Finset.card_univ,Fintype.card_fin]
      linarith [Nat.cast_nonneg (α := ℝ) m]
    simp [hz,hu]
  obtain ⟨s,hs,h⟩ := old_items hm hθ le_rfl hH hflat hx (S z) (norm_pos_iff.mpr hz)
  refine ⟨s,?_,?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_right (by linarith : 1-1/100 ≤ 1-2*θ) (by positivity)) hs
  intro i hi
  obtain ⟨hh,hv⟩ := h i hi
  have dr := NeZero.pos r
  have dd := NeZero.pos d
  obtain ⟨h₁,h₂⟩ := old_scales (by positivity) (by positivity) hL (norm_nonneg _)
    ha hu he hθ hC (by positivity) hm' hv (by positivity)
  exact ⟨hh.trans h₁,h₂⟩

omit [NeZero r] [NeZero d] in
theorem inner_dot {q : ℕ} (v w : Direction q) :
    ⟪v.val,w.val⟫_ℝ = v.val ⬝ᵥ w.val := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct_comm]

end CausalEraseGatesRaiseLinearAttentionRecall
