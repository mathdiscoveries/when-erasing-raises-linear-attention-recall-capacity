/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.RepairCapBudget

/-!
# Cap estimates for later queries and rivals
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


variable {L Q d r μ δ u m D P : ℝ}

/-- Convert the one-cap estimate into per-query and total allowances.
P is the number of points in the preceding batch. -/
theorem later_cap_cost (hQ : 0 < Q) (he : L = log Q) (hμ : 1 ≤ μ)
    (hu : 1 ≤ u) (hδ : 0 < δ) (hδ' : 200000000*u ≤ δ*L)
    (hL : 10000000*u ≤ L) (hm : 0 < m) (hm' : log m ≤ L)
    (hp : 0 < P) (hp' : log P ≤ L) :
    let g := (1+δ/2)*(L+log μ)
    let N := P*Q^(-δ/2)/μ
    let q := N/Q
    P*exp (-g) ≤ q ∧ m*q ≤ N ∧ 0 < N ∧ log (1+N) ≤ L-990000*u ∧
      0 < q ∧ log q ≤ -990000*u := by
  intro g N q
  have hμ' : 0 < μ := by linarith
  have h₀ := log_nonneg hμ
  have h₁ : 0 < N := by unfold N; positivity
  have h₂ : 0 < q := by unfold q; positivity
  have h₃ : log N = log P + (-δ/2)*L - log μ := by
    unfold N
    rw [log_div (by positivity) hμ'.ne',log_mul hp.ne' (by positivity),log_rpow hQ,he]
  have h₄ : log q = log N - L := by unfold q; rw [log_div h₁.ne' hQ.ne',he]
  refine ⟨?_,?_,h₁,?_,h₂,by linarith⟩
  · apply (log_le_log_iff (by positivity) h₂).mp
    rw [log_mul hp.ne' (by positivity),log_exp]
    unfold g
    linarith [mul_nonneg hδ.le h₀]
  · apply (log_le_log_iff (by positivity) h₁).mp
    rw [log_mul hm.ne' h₂.ne']; linarith
  apply log_pair_budget (by positivity) h₁
  · rw [log_one]; linarith
  linarith

theorem later_cap_tests (hu : 1 ≤ u) (hL : 0 < L) (he : L = log r+log d)
    (hμ : 1 ≤ μ) (hd : 0 < d) (hr : 0 < r) (hm : 0 < m) (hm₀ : L-u ≤ log m)
    (hD : 0 < D) (hD' : log D ≤ u) (hD₁ : 20 ≤ D*δ)
    (hδ : δ ∈ Set.Ioc (0:ℝ) (1/2)) (ht : exp (-u) ≤ δ/100)
    (hload : 2*m*(L+log μ) ≤ (1-δ)*r*d) :
    let τ := 1-10*(δ/100)
    let C := (1+δ/100)*m/d
    let g := (1+δ/2)*(L+log μ)
    0 < τ ∧ 0 ≤ g ∧ 10*L ≤ D*(g-L) ∧ 2*(C + D*exp (log r-50*u))*g ≤ r*τ^2 ∧
    2*C*g ≤ r*τ^2 := by
  intro τ C g
  obtain ⟨h1,h2,h3,_,h4,_⟩ := repair_cap_budget hδ hL (by linarith [log_nonneg hμ])
    hd hr hm hload (le_refl 0) (by positivity) hD₁ hD
  obtain ⟨_,_,h5⟩ := repair_slack_budget hu ht hm hm₀ hd he hD hD'
  have h6 : 2*(C+D*exp (log r-50*u))*g ≤ r*τ^2 := by
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 (by norm_num)) h2).trans h4
  refine ⟨by unfold τ; linarith [hδ.1],h2,h3,h6,?_⟩
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (by positivity)) (by norm_num)) h2) h6
end CausalEraseGatesRaiseLinearAttentionRecall
