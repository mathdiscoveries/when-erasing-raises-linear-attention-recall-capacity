/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Packing

/-!
# Uniform approximation of flat coefficients by a finite subset
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


/-- Coefficients with unit Euclidean bound and the coordinate cutoff of §4.1(ii). -/
abbrev FlatCoefficients (m : ℕ) (T : ℝ) :=
  {a : Fin m → ℝ // ∑ i, (a i)^2 ≤ 1 ∧ ∀ i, |a i| ≤ T/√m}

theorem flat_net {m : ℕ} (hm : 0 < m) {T ζ : ℝ} (hT : 1 ≤ T) (hζ : 0 < ζ) :
    ∃ s : Finset (FlatCoefficients m T), (s.card:ℝ) ≤ ((T+ζ/2)/(ζ/2))^m ∧
      ∀ a : FlatCoefficients m T, ∃ b ∈ s, ∃ c : FlatCoefficients m T,
        a.val = b.val + ζ • c.val := by
  have ht : 0 < T := lt_of_lt_of_le one_pos hT
  have h (a : FlatCoefficients m T) : ‖a.val‖ ≤ T/√m :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => by
      simpa only [Real.norm_eq_abs] using a.property.2 i
  obtain ⟨s,hs,hc⟩ := ball_net (fun a : FlatCoefficients m T => a.val)
    (show 0 < T/√m by positivity) h (show 0 < ζ/√m by positivity)
  refine ⟨s,hs.trans_eq ?_,fun a => ?_⟩
  · rw [Module.finrank_pi,Fintype.card_fin]
    congr 1
    field_simp
  obtain ⟨b,hb,he⟩ := hc a
  rw [dist_eq_norm] at he
  let c := ζ⁻¹ • (a.val - b.val)
  have hci (i : Fin m) : |c i| ≤ 1/√m := by
    have hu := (norm_le_pi_norm (a.val-b.val) i).trans he
    rw [Real.norm_eq_abs] at hu
    change |ζ⁻¹ * ((a.val-b.val) i)| ≤ _
    rw [abs_mul,abs_of_pos (inv_pos.mpr hζ)]
    refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ ζ⁻¹)).trans_eq ?_
    field_simp
  have hcs : ∑ i, (c i)^2 ≤ 1 := by
    calc
      _ ≤ ∑ _ : Fin m, (1/√m)^2 := Finset.sum_le_sum fun i _ =>
        by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hci i) 2
      _ = 1 := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,div_pow,
          Real.sq_sqrt (by positivity)]
        field_simp
  refine ⟨b,hb,⟨c,hcs,fun i => (hci i).trans
    (div_le_div_of_nonneg_right hT (by positivity))⟩,?_⟩
  change a.val = b.val + ζ • ζ⁻¹ • (a.val-b.val)
  rw [smul_inv_smul₀ hζ.ne',add_sub_cancel]

/-- Use the worst residual on the same coefficient set to absorb approximation error. -/
theorem absorb_net {ι : Type*} {f : ι → ℝ} {s : Finset ι}
    (hb : BddAbove (Set.range f)) {ζ : ℝ} (hζ : ζ ∈ Set.Ico (0:ℝ) 1)
    (hc : ∀ a, ∃ b ∈ s, ∃ c, f a ≤ f b + ζ*f c)
    {A : ℝ} (hs : ∀ b ∈ s, f b ≤ (1-ζ)*A) (a : ι) : f a ≤ A := by
  let M := sSup (Set.range f)
  have hm (i) : f i ≤ M := le_csSup hb ⟨i,rfl⟩
  have hu : M ≤ (1-ζ)*A + ζ*M := by
    refine csSup_le ⟨_,a,rfl⟩ ?_
    rintro _ ⟨i,rfl⟩
    obtain ⟨b,hb',c,h⟩ := hc i
    exact h.trans (add_le_add (hs b hb') (mul_le_mul_of_nonneg_left (hm c) hζ.1))
  refine (hm a).trans (le_of_mul_le_mul_left ?_ (sub_pos.mpr hζ.2))
  linarith

end CausalEraseGatesRaiseLinearAttentionRecall
