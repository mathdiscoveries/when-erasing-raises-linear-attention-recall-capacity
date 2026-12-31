/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Mode

/-!
# Rounding the geometric interpolation between epoch lengths
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


variable {Q δ : ℝ} {A B N : ℕ}

/-- The zero-based index runs from 0 to N, so there are N+1 epochs. -/
theorem rounded_epochs (hQ : 1 ≤ Q) (hδ : 0 < δ) (hN : 24/δ ≤ N)
    (hB : 1 ≤ B) (hAB : B ≤ A) (hA : (A:ℝ) ≤ Q) :
    ∃ T : ℕ → ℕ,
      T 0 = A ∧ T N = B ∧
      (∀ i, T i = ⌈(A:ℝ)^(1-(i:ℝ)/N) * (B:ℝ)^((i:ℝ)/N)⌉₊) ∧
      Antitone T ∧
      (∀ i, i ≤ N → B ≤ T i ∧ T i ≤ A) ∧
      (∀ i, i < N → (T i:ℝ) ≤ 2*Q^(δ/24)*T (i+1)) := by
  have hb : 1 ≤ (B:ℝ) := by exact_mod_cast hB
  have hab : (B:ℝ) ≤ A := by exact_mod_cast hAB
  have hn : 0 < (N:ℝ) := lt_of_lt_of_le (by positivity) hN
  have ha : 0 < (A:ℝ) := by linarith
  let f (i : ℕ) := (A:ℝ)^(1-(i:ℝ)/N) * (B:ℝ)^((i:ℝ)/N)
  let T (i : ℕ) := ⌈f i⌉₊
  have e0 : f 0 = A := by simp [f]
  have eN : f N = B := by simp [f,div_self hn.ne']
  have r1 : 1 ≤ (A:ℝ)/B := (one_le_div (by positivity)).mpr hab
  have rQ : (A:ℝ)/B ≤ Q := (div_le_self ha.le hb).trans hA
  have hratio : ((A:ℝ)/B)^(1/(N:ℝ)) ≤ Q^(δ/24) := by
    refine (rpow_le_rpow (by positivity) rQ (by positivity : 0 ≤ 1/(N:ℝ))).trans
      (rpow_le_rpow_of_exponent_le hQ ?_)
    rw [div_le_div_iff₀ hn (by norm_num)]
    rw [div_le_iff₀ hδ] at hN
    linarith
  have step (i : ℕ) : f i = ((A:ℝ)/B)^(1/(N:ℝ)) * f (i+1) := by
    unfold f
    rw [Nat.cast_add,Nat.cast_one,div_rpow ha.le (by positivity)]
    rw [div_mul_eq_mul_div,← mul_assoc,← rpow_add ha,
      show 1/(N:ℝ) + (1-((i:ℝ)+1)/N) = 1-(i:ℝ)/N by ring,
      mul_div_assoc,← rpow_sub (by positivity : 0 < (B:ℝ)),
      show ((i:ℝ)+1)/N - 1/N = (i:ℝ)/N by ring]
  have hf (i : ℕ) : 0 ≤ f i := by unfold f; positivity
  have hanti : Antitone f := by
    apply antitone_nat_of_succ_le
    intro i
    conv => rhs; rw [step i]
    exact le_mul_of_one_le_left (hf _) (one_le_rpow r1 (by positivity))
  have ht : Antitone T := fun _ _ h => Nat.ceil_mono (hanti h)
  have ht0 : T 0 = A := by simp [T,e0]
  have htN : T N = B := by simp [T,eN]
  refine ⟨T,ht0,htN,fun _ => rfl,ht,fun i hi =>
    ⟨htN ▸ ht hi,ht0 ▸ ht (Nat.zero_le i)⟩,?_⟩
  intro i hi
  have hi' : 1 ≤ f i := hb.trans (eN ▸ hanti hi.le)
  calc
    (T i:ℝ) ≤ 2*f i := by
      unfold T
      linarith [Nat.ceil_lt_add_one (hf i)]
    _ = 2*((A:ℝ)/B)^(1/(N:ℝ))*f (i+1) := by rw [step i,mul_assoc]
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hratio (by norm_num))
      (Nat.le_ceil _) (hf _) (by positivity)

end CausalEraseGatesRaiseLinearAttentionRecall
