/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.WindowSum

/-!
# Recursive control of the readout just before each late update
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


variable {N n : ℕ} {V K : Fin N → Fin N → ℝ} {b w : Fin N → ℝ}
    {Y : ℕ → Fin N → Fin N → ℝ} {A R c W X U : ℝ}

theorem late_readout
    (step : ∀ t v i : Fin N, Y (t.val+1) v i =
      Y t.val v i + K t i * (w t*V v t - b t*Y t.val v t))
    (hA : 0 ≤ A) (hR : 0 ≤ R) (hc : 0 ≤ c) (hW : 0 ≤ W)
    (hb : ∀ t : Fin N, n ≤ t.val → b t ∈ Set.Icc 0 c)
    (hw : ∀ t : Fin N, n ≤ t.val → |w t| ≤ W)
    (hU : 0 ≤ U) (hr : ((N-n:ℕ):ℝ)*R ≤ 1/4)
    (ha : ((N-n:ℕ):ℝ)*A*c ≤ 1/4)
    (hK : ∀ t i : Fin N, n ≤ t.val → n ≤ i.val → t ≠ i → |K t i| ≤ A)
    (v : Fin N) (hv : V v v = 1)
    (hV : ∀ t : Fin N, n ≤ t.val → t ≠ v → |V v t| ≤ R)
    (hY : ∀ i : Fin N, n ≤ i.val → |Y n v i| ≤ U) :
    ∀ i : Fin N, n ≤ i.val → |Y i.val v i| ≤ 2*(U+A*W) := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro hi
    have h := window_sum step hA hR hc hW hb hw v hv hV le_rfl hi i.isLt.le i
      (fun t ht ht' => hK t i ht hi (ne_of_lt ht')) (X := 2*(U+A*W))
      (fun t ht ht' => ih t ht' ht)
    have hbound : ((i.val-n:ℕ):ℝ)*(A*(W*R+c*(2*(U+A*W)))) ≤ U+A*W := by
      calc
        _ ≤ ((N-n:ℕ):ℝ)*(A*(W*R+c*(2*(U+A*W)))) := by gcongr; exact i.isLt.le
        _ = ((N-n:ℕ):ℝ)*R*(A*W) + ((N-n:ℕ):ℝ)*A*c*(2*(U+A*W)) := by ring
        _ ≤ 1/4*(A*W) + 1/4*(2*(U+A*W)) := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg hA hW]
    have hw' : |if n ≤ v.val ∧ v.val < i.val then K v i*w v else 0| ≤ A*W := by
      split
      · next hvi =>
        rw [abs_mul]
        exact mul_le_mul (hK v i hvi.1 hi (ne_of_lt hvi.2)) (hw v hvi.1) (abs_nonneg _) hA
      · rw [abs_zero]; positivity
    have H := abs_le.mp (h.trans hbound)
    have HW := abs_le.mp hw'
    have HY := abs_le.mp (hY i hi)
    exact abs_le.mpr ⟨by linarith,by linarith⟩

end CausalEraseGatesRaiseLinearAttentionRecall
