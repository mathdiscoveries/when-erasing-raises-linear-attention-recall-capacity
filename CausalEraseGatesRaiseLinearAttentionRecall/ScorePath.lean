/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Margins

/-!
# Accumulated one-sided score errors
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


variable {E a : ℕ} {z t : ℝ} (f : ℕ → ℝ)

theorem drift_to_end (ha : a ≤ E) (hz : 0 ≤ z)
    (hs : ∀ e, a ≤ e → e < E → f (e+1) ≤ f e + z) :
    f E ≤ f a + E*z := by
  induction E, ha using Nat.le_induction with
  | base => exact le_add_of_nonneg_right (by positivity)
  | succ n hn ih =>
    have h := ih (fun e he h => hs e he (Nat.lt_succ_of_lt h))
    rw [Nat.cast_succ]
    linarith [hs n hn (Nat.lt_succ_self n)]

/-- A main query against a later competitor is tested on the state
immediately before that competitor's arrival. The final batch gets no repair. -/
theorem later_rival_path (ha : a < E) (hz : 0 ≤ z) (ht : ((E:ℝ)+2)*z ≤ t)
    (hf : f a ≤ 1.5) (hin : f (a+1) ≤ f a + z)
    (hnext : a+1 < E → f (a+2) ≤ f (a+1) - (if 1-10*t ≤ f a then 2 else 0) + z)
    (hlast : a+1 = E → f a < 1-10*t)
    (hs : ∀ e, a+2 ≤ e → e < E → f (e+1) ≤ f e + z) :
    ∃ x : ℝ, x ≤ 1.5 ∧ f E ≤ x - (if 1-10*t ≤ x then 2 else 0) + t := by
  refine ⟨f a,hf,?_⟩
  rcases (show a+1 ≤ E from ha).eq_or_lt with he | he
  · rw [ite_eq_right (hlast he).not_ge,← he]
    linarith [show 0 ≤ (E:ℝ)*z by positivity]
  have h := drift_to_end f he hz hs
  linarith [hnext he]

theorem main_rival_path (hE : 0 < E) (hz : 0 ≤ z) (ht : ((E:ℝ)+2)*z ≤ t)
    {x : ℝ} (h₀ : f 0 ≤ x + z)
    (h₁ : f 1 ≤ f 0 - (if 1-10*t ≤ x then 2 else 0) + z)
    (hs : ∀ e, 1 ≤ e → e < E → f (e+1) ≤ f e + z) :
    f E ≤ x - (if 1-10*t ≤ x then 2 else 0) + t := by
  linarith [drift_to_end f hE hz hs]

theorem main_own_path (hE : 0 < E) (hz : 0 ≤ z) (ht : ((E:ℝ)+2)*z ≤ t)
    {x : ℝ} (h₀ : 1 + x - z ≤ f 0)
    (h₁ : f 0 + (if x ≤ -t then 2 else 0) - z ≤ f 1)
    (hs : ∀ e, 1 ≤ e → e < E → f e - z ≤ f (e+1)) :
    1 + x + (if x ≤ -t then 2 else 0) - t ≤ f E := by
  have h := drift_to_end (fun e => -f e) hE hz (fun e he he' => by
    linarith [hs e he he'])
  linarith

theorem fresh_gap_path (g : ℕ → ℝ) {b : ℕ} {w : ℝ} (hw : 4 ≤ w)
    (ha : a ≤ E) (hb : b ≤ E) (hz : 0 ≤ z) (ht : ((E:ℝ)+2)*z ≤ 1/20)
    (hown : w - 1.5 - z*(1+w) ≤ f a) (hrival : g b ≤ 1.5 + z*(1+w))
    (hs : ∀ e, a ≤ e → e < E → f e - z*(1+w) ≤ f (e+1))
    (hr : ∀ e, b ≤ e → e < E → g (e+1) ≤ g e + z*(1+w)) :
    w - 3 - 1/10*(1+w) ≤ f E - g E := by
  have h₀ : 0 ≤ 1+w := by linarith
  have h := drift_to_end (fun e => -f e) ha (mul_nonneg hz h₀) (fun e he he' => by
    linarith [hs e he he'])
  linarith [drift_to_end g hb (mul_nonneg hz h₀) hr,
    mul_le_mul_of_nonneg_right ht h₀,mul_nonneg hz h₀]
end CausalEraseGatesRaiseLinearAttentionRecall
