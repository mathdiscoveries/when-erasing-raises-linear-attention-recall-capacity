/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.FiniteConverse

/-!
# Decay of the terminal window errors for polynomial aspect ratios
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


variable {L k δ B C γ : ℝ} {r d m w : ℕ}

theorem window_decay (hL : 1 ≤ L) (hk : 0 < k) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hr : 0 < r) (hd : 0 < d) (hB : k*L ≤ B) (hd' : k*L ≤ log d)
    (erase : Bool) (hb : B = log ((if erase then min r d else r : ℕ):ℝ))
    (hw : w = ⌊Real.exp ((1/2-δ/16)*B)⌋₊) (hw' : 0 < w)
    (hC : 0 < C)
    (hs : L^2*Real.exp (-(k*δ/16)*L) ≤ 1/6400)
    (hl : L^2*Real.exp (-(k*δ/16)*L) ≤ γ/(23040*C)) :
    ∃ A R G τ : ℝ, 0 < A ∧ 0 ≤ R ∧ (d:ℝ)*A^2 = 40*L ∧ 40*L ≤ (r:ℝ)*R^2 ∧
      A ≤ τ ∧ R ≤ 1/2 ∧ 1 ≤ G ∧ 0 ≤ τ ∧ τ*G ≤ 1/20 ∧
      (w:ℝ)*R ≤ τ ∧ (w:ℝ)*A*(if erase then 1 else 0) ≤ τ ∧
      G = A*(8*√d) ∧ 72*τ*G*C*√L ≤ γ ∧ (w:ℝ) ≤ (r:ℝ)*d := by
  have hpos : 0 < L := by linarith
  let u := √(40*L)
  let D := Real.exp (-(k*δ/16)*L)
  have hD : 0 < D := Real.exp_pos _
  have hu : 0 < u := by unfold u; positivity
  have hu' : u^2 = 40*L := Real.sq_sqrt (by positivity)
  have hB' : 0 ≤ B := (by positivity : 0 ≤ k*L).trans hB
  have hbr : B ≤ log r := by
    rw [hb]
    apply log_le_log (by split <;> positivity)
    split <;> simp
  have hw₀ : (w:ℝ) ≤ Real.exp ((1/2-δ/16)*B) := by rw [hw]; exact Nat.floor_le (by positivity)
  have hw₁ : (w:ℝ) ≤ (r:ℝ)*d := by
    refine hw₀.trans (le_trans (b := (r:ℝ)) ?_ ?_)
    · exact (Real.exp_le_exp.mpr (show (1/2-δ/16)*B ≤ log r by nlinarith)).trans
        (Real.exp_log (by positivity)).le
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hd)
  have key (x : ℝ) (hx : 0 < x) (hlx : k*L ≤ log x) (a : ℝ)
      (ha : a ≤ Real.exp ((1/2-δ/16)*log x)) : a*(u/√x) ≤ u*D := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    have he : Real.exp ((1/2-δ/16)*log x) ≤ D*√x := by
      unfold D
      rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hx,← Real.exp_add,Real.exp_le_exp]
      nlinarith
    exact (mul_le_mul_of_nonneg_right (ha.trans he) hu.le).trans (by ring_nf; exact le_rfl)
  have hwr := key r (by positivity) (hB.trans hbr) w
    (hw₀.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hbr (by linarith))))
  have ha := key d (by positivity) hd' 1 (Real.one_le_exp (mul_nonneg
    (by linarith) ((by positivity : 0 ≤ k*L).trans hd')))
  rw [one_mul] at ha
  have hwa : (w:ℝ)*(u/√d)*(if erase then 1 else 0) ≤ u*D := by
    split
    · rename_i h
      rw [mul_one]
      apply key d (by positivity) hd'
      have hbd : B ≤ log d := by rw [hb,ite_eq_left h]; exact log_le_log (by positivity) (by simp)
      exact hw₀.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hbd (by linarith)))
    rw [mul_zero]
    positivity
  have hg : 1 ≤ 8*u := by nlinarith
  have ht : u*D*(8*u) = 320*L*D := by linarith only [congrArg (fun z => z*D) hu']
  have ht' : u*D*(8*u) ≤ 1/20 := by
    rw [ht]
    change L^2*D ≤ _ at hs
    linarith [mul_le_mul_of_nonneg_right (show L ≤ L^2 by nlinarith) hD.le]
  refine ⟨u/√d,u/√r,8*u,u*D,by positivity,by positivity,?_,?_,ha,?_,hg,by positivity,
    ht',hwr,hwa,?_,?_,hw₁⟩
  · rw [div_pow,hu',Real.sq_sqrt (by positivity)]
    field_simp
  · rw [div_pow,hu',Real.sq_sqrt (by positivity)]
    exact le_of_eq (by field_simp)
  · have h₁ : 1 ≤ (w:ℝ) := by exact_mod_cast hw'
    linarith [(le_mul_of_one_le_left (by positivity : 0 ≤ u/√r) h₁).trans hwr,
      le_mul_of_one_le_right (by positivity : 0 ≤ u*D) hg]
  · field_simp
  · have hh : √L ≤ L := Real.sqrt_le_iff.mpr ⟨hpos.le,by nlinarith⟩
    change L^2*D ≤ _ at hl
    rw [le_div_iff₀ (by positivity)] at hl
    rw [mul_assoc 72 _ (8*u),ht]
    calc
      _ ≤ 72*(320*L*D)*C*L := by gcongr
      _ ≤ _ := by linarith only [hl]

end CausalEraseGatesRaiseLinearAttentionRecall
