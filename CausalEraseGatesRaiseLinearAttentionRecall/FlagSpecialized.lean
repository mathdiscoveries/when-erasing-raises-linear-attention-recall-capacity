/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.FlagBudget
public import CausalEraseGatesRaiseLinearAttentionRecall.FlagRepair

/-!
# Signal bounds for the symmetric schedule matrix
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


/-- Use the count and operator bounds even when the actual count vanishes. -/
theorem flag_monotone {n N h H a A Z D R W : ℝ}
    (hn : 0 ≤ n) (hn' : n ≤ N) (hh : 0 ≤ h) (hh' : h ≤ H)
    (ha : 0 < a) (hA : 0 ≤ A) (hz : 0 ≤ Z) (hd : 0 ≤ D) (hr : 0 ≤ R) (hw : 0 ≤ W) :
    let c := 2/a
    2*√(n*(D*(c*2) + c*(c*Z)*(D + n*A))) ≤
      2*√(N*(D*(c*2) + c*(c*Z)*(D + N*A))) ∧
    (D + n*A)*(h*(2/√a)) + (D*(c*W) + n*(c*R))*h ≤
      (D + N*A)*(H*(2/√a)) + (D*(c*W) + N*(c*R))*H ∧
    D*(2*A) + c*Z*(D + n*A) + R*(D*(c*W) + n*(c*R)) ≤
      D*(2*A) + c*Z*(D + N*A) + R*(D*(c*W) + N*(c*R)) := by
  have hN := hn.trans hn'
  have hH := hh.trans hh'
  dsimp only
  refine ⟨?_,?_,?_⟩ <;> gcongr

open Matrix
open scoped InnerProductSpace RealInnerProductSpace Matrix.Norms.L2Operator
variable {m r d D : ℕ} (I J P : Finset (Fin m))
    (S M : Sample r d m → Matrix (Fin r) (Fin d) ℝ)
    (x : Sample r d m) {C τ A η N u₀ : ℝ}
local notation "K" => (fun i => Subtype.val (Prod.fst (x i)))
local notation "V" => (fun i => Subtype.val (Prod.snd (x i)))
local notation "u" => (fun i => Matrix.toEuclideanLin (Matrix.transpose (M x)) (V i))
local notation "w" => (fun i => Matrix.toEuclideanLin (S x) (K i))
local notation "L" => (fun j => dangerList D I w C τ (Prod.snd (x j)))
local notation "a₀" => exp (log d-20*u₀)
local notation "Z₀" => exp (log d/2+30*u₀)
local notation "R₀" => exp (5*u₀)
local notation "W₀" => exp (log d/2+u₀)

set_option maxHeartbeats 1000000 in
/-- Section 3.7, (3.11) on the logarithmic scales. The flag count
can be zero, and the bound is on the actual schedule matrix. -/
theorem flag_specialized (hu₀ : 1 ≤ u₀) (hd₀ : 10000000*u₀ ≤ log d)
    (ha : 0 < A) (ha' : log A ≤ u₀-log d/2)
    (hD₀ : 0 < D) (hD₁ : log D ≤ u₀)
    (hn : 0 < N) (hN : log (1+N) ≤ log d-29000000*u₀)
    (hη : 0 < η) (hη' : log η = (10000*u₀+log (1+N)-log d)/2)
    (hcount : (∑ j ∈ J, ((L j).card:ℝ)) ≤ exp (1000*u₀)*(1+N))
    (hop : ‖M x‖ ≤ exp (log r/2+10*u₀))
    (hi : I ⊆ P) (hj : J ⊆ P)
    (hD : ∀ i ∈ I, (J.filter fun j => τ ≤ ⟪w i,V j⟫_ℝ).card < D)
    (hD' : ∀ j ∈ J, (I.filter fun i => τ ≤ ⟪w i,V j⟫_ℝ).card < D)
    (he : ∀ i ∈ I, ‖w i‖^2 ≤ C)
    (hk : ∀ i ∈ P, ∀ t ∈ I, t ≠ i → |⟪K t,K i⟫_ℝ| ≤ A)
    (hu : ∀ j ∈ J, a₀ ≤ ‖u j‖^2)
    (hu' : ∀ j ∈ J, ∀ l ∈ P, j ≠ l → |⟪u j,u l⟫_ℝ| ≤ Z₀)
    (hm : ∀ t ∈ I, ∀ l ∈ P, |⟪u l,K t⟫_ℝ| ≤ R₀)
    (ho : ∀ j ∈ J, ∀ i ∈ P, j ≠ i → |⟪u j,K i⟫_ℝ| ≤ R₀)
    (hd : ∀ j ∈ J, |⟪u j,K j⟫_ℝ| ≤ W₀) :
    let G := eraseCorrection I J C τ S M D x
    let H := repairCut η G
    H = G ∧
    (∀ i ∈ P, ‖(M x).toEuclideanLin (H.toEuclideanLin (K i))‖ ≤ exp (log r/2-100000*u₀)) ∧
    ∀ i ∈ P, ∀ l ∈ P, |⟪V l,(M x).toEuclideanLin (H.toEuclideanLin (K i))⟫_ℝ -
      (if i ∈ I ∧ l ∈ J ∧ τ ≤ ⟪w i,V l⟫_ℝ then 2 else 0)| ≤ exp (-100000*u₀) := by
  have hn' : log (exp (1000*u₀)*(1+N)) ≤ log (1+N)+1000*u₀ := by
    rw [log_mul (by positivity) (by positivity),log_exp,add_comm]
  obtain ⟨h₁,h₂,h₃⟩ := flag_budget (r := (r:ℝ)) hu₀ hd₀ ha ha' (by positivity) hD₁
    (by positivity) hn' hN hη hη'
  have h := flag_repair I J P S M x (η := η) (exp_pos _) ha.le
    (exp_pos _).le (exp_pos _).le (exp_pos _).le hi hj hD hD' he hk hu hu' hm ho hd
  obtain ⟨h₄,h₅,h₆⟩ := flag_monotone
    (Finset.sum_nonneg fun j _ => Nat.cast_nonneg (L j).card) hcount (norm_nonneg (M x)) hop
    (exp_pos (log d-20*u₀)) ha.le (exp_pos (log d/2+30*u₀)).le
    (Nat.cast_nonneg D) (exp_pos (5*u₀)).le (exp_pos (log d/2+u₀)).le
  obtain ⟨h₇,h₈,h₉⟩ := h (h₄.trans h₁)
  exact ⟨h₇,fun i hp => (h₈ i hp).trans (h₅.trans h₂),
    fun i hp l hl => (h₉ i hp l hl).trans (h₆.trans h₃)⟩
end CausalEraseGatesRaiseLinearAttentionRecall
