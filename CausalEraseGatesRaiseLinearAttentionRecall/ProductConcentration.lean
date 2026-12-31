/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.ProductIncrement
public import CausalEraseGatesRaiseLinearAttentionRecall.ProductGate
public import CausalEraseGatesRaiseLinearAttentionRecall.ProductBias

/-!
# Concentration of clipped ordered erase products
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r d T : ℕ} [NeZero d]
    {H P : Matrix (Fin d) (Fin d) ℝ} {δ s c β a p e : ℝ}
    {B : Matrix (Fin d) (Fin d) ℝ} {b : Direction d → ℝ}
open scoped Matrix.Norms.L2Operator
variable (hB : B = @integral (Direction d) (Matrix (Fin d) (Fin d) ℝ)
  Matrix.instL2OpNormedAddCommGroup Matrix.instL2OpNormedSpace _ (spherical d)
  (fun k => b k • vecMulVec k.val k.val))

open scoped Matrix.Norms.Frobenius
set_option maxHeartbeats 400000 in
include hB in
/-- Finite form of the product estimate in Section 3.7 for a fixed test M.
Take P to be the identity for the full Frobenius test and the projector
onto z for the image test. The norm error includes the mean bias e per entry. -/
theorem product_concentration (M : Matrix (Fin r) (Fin d) ℝ)
    (l : List ι) (hl : l.Nodup) (hq : l.length ≤ T)
    (hH : H.IsHermitian) (hf : √((Hᵀ*H).trace) ≤ 1/2) (hT : 0 < T)
    (hb : β ∈ Set.Icc (0:ℝ) 1) (hm : Measurable b) (ht : ∀ k, b k ∈ Set.Icc (0:ℝ) 1)
    (hp : (spherical d).real {k | 2*β < b k} ≤ p)
    (hd : 0 ≤ δ) (hs : s ≤ d*δ^2)
    (hP : (P = 1 ∧ c = 1) ∨ (‖P‖ ≤ 1 ∧ c = δ))
    (he : 0 ≤ e) (ha : 0 < a)
    (hu : 2*β*(δ*‖M‖)*(2*c) ≤ a/4)
    (hv : (l.length:ℝ)*((2*β*(δ*‖M‖)*(2*c))^2 +
      (p + (√2*exp (-s/4) + √2*exp (-s/4)))*(2*‖M‖)^2) ≤ (a/4)^2) :
    let A := (1-β/d) • cfc (fun x : ℝ => (1-x)^((1:ℝ)/T)) H
    (∀ i j, |(1-A-B) i j| ≤ e) →
    (Measure.pi fun _ : ι => spherical d).real {x |
      a*s + 2*T*‖M‖*(d*e) ≤
        ‖(M*(l.map fun j => 1 - b (x j) • vecMulVec (x j).val (x j).val).prod -
          M*A^l.length)*P‖} ≤
      (exp (1-s) + l.length*(p + (√2*exp (-s/4) + √2*exp (-s/4))))*exp (5/16) := by
  let _ := spherical_probability d
  intro A hmean
  let Y (k : Direction d) := b k • vecMulVec k.val k.val
  obtain ⟨F,hF⟩ := test_embedding (r := r) P
  simp only [← frobenius_trace] at hF
  obtain ⟨hY,hi⟩ := factor_integrable hm ht
  have hp' := measureReal_nonneg.trans hp
  have hN (x : ι → Direction d) (i : Fin l.length) :=
    Real.sqrt_le_sqrt (prefix_energy M x (fun j => b (x j)) (l.take i.val) (fun j _ => ht _))
  have hi' := centered_product (spherical d) M F A l hl hY hi hB hN ha
    (by positivity : 0 ≤ p + (√2*exp (-s/4) + √2*exp (-s/4))) hu hv
  have hA : Aᵀ = A := by
    unfold A
    rw [transpose_smul,← conjTranspose_eq_transpose_of_trivial]
    exact congrArg (fun C => (1-β/d) • C) (cfc_predicate _ H : IsSelfAdjoint
      (cfc (fun x : ℝ => (1-x)^((1:ℝ)/T)) H))
  specialize hi' (fun N hn q hq' => by
    rw [← frobenius_trace,← frobenius_trace] at hn
    simp only [hF]
    exact increment_projector N M hn (by rw [transpose_pow,hA])
      (fun D => suffix_norm D hH hf hb hT (hq'.trans hq)) hd hs hb.1 hP b ht hp) s
  simp only [hF] at hi'
  refine (measureReal_mono ?_).trans hi'
  intro x hx
  let Z := M*(l.map fun j => 1 - Y (x j)).prod - M*A^l.length
  let W := ∑ i : Fin l.length,
    M*((l.take i.val).map fun j => 1 - Y (x j)).prod *
      (Y (x l[i.val]) - B) * A^(l.length-(i.val+1))
  have hZ : ‖Z+W‖ ≤ 2*T*‖M‖*(d*e) :=
    product_bias M x (fun j => b (x j)) l (fun j _ => ht _) hH hf hb hT hq B he hmean
  change a*s + 2*T*‖M‖*(d*e) ≤ ‖Z*P‖ at hx
  change a*s ≤ ‖W*P‖
  have hh := (test_contraction (Z+W) (hP.imp And.left And.left)).trans hZ
  rw [Matrix.add_mul] at hh
  have h := norm_sub_le (Z*P+W*P) (W*P)
  rw [add_sub_cancel_right] at h
  exact le_of_add_le_add_right (hx.trans (h.trans
    ((add_le_add_left hh _).trans_eq (add_comm _ _))))
end CausalEraseGatesRaiseLinearAttentionRecall
