/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.WindowReadout

/-!
# Score errors on old keys and on a late key after its own update
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


variable {N n : ℕ} {V K : Fin N → Fin N → ℝ} {b w : Fin N → ℝ}
    {Y : ℕ → Fin N → Fin N → ℝ} {A R c W X U : ℝ}

theorem readout_tail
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
    (hY : ∀ i : Fin N, n ≤ i.val → |Y n v i| ≤ U) (hn : n ≤ N) :
    (∀ i : Fin N, (∀ t : Fin N, n ≤ t.val → |K t i| ≤ A) →
      |Y N v i - Y n v i - (if n ≤ v.val then K v i*w v else 0)| ≤
        ((N-n:ℕ):ℝ)*(A*(W*R+c*(2*(U+A*W))))) ∧
    ∀ j : Fin N, n ≤ j.val → v.val ≤ j.val → K j j = 1 → c ≤ 1 →
      |Y N v j - w j*V v j| ≤ 2*(U+A*W) + ((N-n:ℕ):ℝ)*(A*(W*R+c*(2*(U+A*W)))) := by
  have hy := late_readout step hA hR hc hW hb hw hU hr ha hK v hv hV hY
  constructor
  · intro i hk
    simpa only [v.isLt,and_true] using
        window_sum step hA hR hc hW hb hw v hv hV le_rfl hn le_rfl i
          (fun t ht _ => hk t ht) (fun t ht _ => hy t ht)
  · intro j hj hvj hkk hc'
    have h := window_sum step hA hR hc hW hb hw v hv hV (Nat.le_succ_of_le hj)
      j.isLt le_rfl j (fun t ht _ => hK t j (by omega) hj (by omega))
      (fun t ht _ => hy t (by omega))
    rw [ite_eq_right (by omega),sub_zero] at h
    have h' : |Y N v j - Y (j.val+1) v j| ≤ ((N-n:ℕ):ℝ)*(A*(W*R+c*(2*(U+A*W)))) := by
      refine h.trans ?_
      gcongr; omega
    have h₀ : |Y (j.val+1) v j - w j*V v j| ≤ 2*(U+A*W) := by
      rw [step,hkk,one_mul,show Y j.val v j + (w j*V v j - b j*Y j.val v j) - w j*V v j =
        (1-b j)*Y j.val v j by ring, abs_mul, abs_of_nonneg (sub_nonneg.mpr ((hb j hj).2.trans hc'))]
      exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (hb j hj).1)).trans (hy j hj)
    rw [show Y N v j - w j*V v j = Y (j.val+1) v j - w j*V v j + (Y N v j - Y (j.val+1) v j) by ring]
    exact (abs_add_le _ _).trans (add_le_add h₀ h')

end CausalEraseGatesRaiseLinearAttentionRecall
