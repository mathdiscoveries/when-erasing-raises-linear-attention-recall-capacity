/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.FailureBudget
public import CausalEraseGatesRaiseLinearAttentionRecall.EraseFinite
public import CausalEraseGatesRaiseLinearAttentionRecall.EraseBudget
public import CausalEraseGatesRaiseLinearAttentionRecall.ProductBudget

/-!
# Joint erase tests at logarithmic scales
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d m T : ℕ} [NeZero d] [NeZero r] {s η β : ℝ}
    (S : Sample r d m → Matrix (Fin r) (Fin d) ℝ)
    (H : Sample r d m → Matrix (Fin d) (Fin d) ℝ)
    (l : List (Fin m))
    (hm : Measurable S) (hh : Measurable H)
    (hH : ∀ x, (H x).IsHermitian) (hf : ∀ x, √(((H x)ᵀ*H x).trace) ≤ η)
    (hu : η ≤ 1/2) (hl : l.Nodup) (hq : l.length = T)
    (hfix : ∀ x y, (∀ i ∉ l, y i = x i) → H y = H x ∧ S y = S x)
    (hT : 0 < T) (hβ : β = s^2*d*(η/T)) (hb : 2*β ≤ 1)
local notation "p₀" => (4*exp (-s/4) + (√2*exp (-s/4) + √2*exp (-s/4)))
local notation "k" => (fun (x : Sample r d m) i => Prod.fst (x i))
local notation "v" => (fun (x : Sample r d m) j => Prod.snd (x j))
local notation "C" => (4 * exp (-s/4) *
  (((d:ℝ)*(d+2)/2 + (d:ℝ)/2*√d)*(3*√d)))

variable {J : Finset (Fin m)}
include hm hh hH hf hu hl hq hfix hT hβ hb in
set_option maxHeartbeats 1800000 in
/-- Section 3.7 with a common projection scale for the product and
noise tests. The displacement is retained in the error terms. -/
theorem erase_specialized {L u₀ : ℝ} (hj : l.toFinset = J)
    (hm' : 0 < m) (hm'' : log m ≤ L)
    (h₀ : 1 ≤ u₀) (hd : 10000000*u₀ ≤ log d) (hr : 10000000*u₀ ≤ log r)
    (he : L = log r+log d) (ht' : log T ≤ log r-5000000*u₀)
    (hs : 10000*L ≤ s) (hs' : log s ≤ u₀)
    (hη : 0 ≤ η) (hβ₁ : 0 < β) (hβ₂ : 2*log β+log T-log d ≤ -27000000*u₀) :
    let a := exp (log d/2-20000*u₀)
    let t := exp (log r/2-20000*u₀)
    let c := exp (-20000*u₀)
    let δ := √(s/d)
    let U := exp (log d/2+u₀)
    let g := 128 + 128*√((T:ℝ)/d)
    let A := fun x => (1-β/d) • cfc (fun u : ℝ => (1-u)^((1:ℝ)/T)) (H x)
    let K := fun x => 1-A x
    let f := fun x (y : Direction d) =>
      (d:ℝ)*(d+2)/2*(y.val ⬝ᵥ (K x *ᵥ y.val)) - (d:ℝ)/2*(K x).trace
    let b := fun x y => if f x y ∈ Set.Icc (0:ℝ) 1 then f x y else 0
    let X := fun x i => 1 - b x (k x i) • vecMulVec (k x i).val (k x i).val
    let Y := fun x => l.foldl (fun M i => M * X x i +
      (4:ℝ) • vecMulVec (v x i).val (k x i).val) (S x)
    let score := fun x (M : Matrix (Fin r) (Fin d) ℝ) i j =>
      ⟪(v x j).val,M.toEuclideanLin (k x i).val⟫_ℝ
    let E := √(2*β*(g*s + (J.card:ℝ)/d))
    (sampleLaw r d m).real {x | ¬ ∀ i j,
      let y := if i ∈ J then (v x i).val else 0
      let z := if i ∈ J then score x (S x) i j else
        (1-β/d)^T*(score x (S x) i j - score x (S x*H x) i j)
      let err := if i ∈ J then δ*(E*U) + 2*β*(δ*U) else a*δ*s + 2*T*U*(d*C)
      √(((Y x-S x)ᵀ*(Y x-S x)).trace) ≤ E*√(((S x)ᵀ*S x).trace) + 4*(t*s) ∧
      ‖Y x‖ ≤ ‖S x‖ + 4*(t*s) ∧
      ‖((Y x)ᵀ).toEuclideanLin (v x j).val‖ ≤ ‖((S x)ᵀ).toEuclideanLin (v x j).val‖ + 4*(c*s+2) ∧
      ‖(Y x).toEuclideanLin (k x i).val - (S x).toEuclideanLin (k x i).val - (4:ℝ) • y‖ ≤
        ‖S x‖*E + 4*(t*s+E) ∧
      (‖((S x)ᵀ).toEuclideanLin (v x j).val‖ ≤ U →
        |score x (Y x) i j - 4*⟪(v x j).val,y⟫_ℝ - z| ≤ err + 4*(c*s+2*δ+E))} ≤ exp (-50*L) := by
  intro a t c δ U g A K f b X Y score E
  have dpos := NeZero.pos d
  have rpos := NeZero.pos r
  have hL : 1 ≤ L := by linarith
  have hs₀ : 0 < s := by linarith
  have hcard : J.card = T := by rw [← hj,List.toFinset_card_of_nodup hl,hq]
  have hJ : Fintype.card J = T := by rw [Fintype.card_coe,hcard]
  have ht : (1:ℝ) ≤ T := by exact_mod_cast hT
  have hk := projection_budget (d := (d:ℝ)) (by positivity) hs₀ hs' hL hs
  have hv := projection_budget (d := (r:ℝ)) (by positivity) hs₀ hs' hL hs
  have hδ : -log d/2 ≤ log δ := by
    unfold δ
    rw [log_sqrt (by positivity),log_div hs₀.ne' (by positivity)]
    linarith [log_nonneg (show 1 ≤ s by linarith)]
  have hU : log U ≤ log d/2+u₀ := (log_exp _).le
  have hp := erase_tail_budget hL hs
  obtain ⟨h1,h2,h3⟩ := erase_product_budget h₀ hd (by linarith : log d ≤ L)
    ht (by linarith) hβ₁ hβ₂ hk.1 hk.2.1 hδ (exp_pos _) hU (by positivity) hp
  obtain ⟨⟨h4,h5⟩,⟨h6,h7⟩,⟨h8,h9⟩,h10,h11⟩ :=
    erase_noise_budget h₀ hd hr he ht ht' hk.1 hk.2.1 hv.1 hv.2.1 hv.2.2.2
  have hcov := covariance_budget (T := (T:ℝ)) (d := (d:ℝ)) h₀ (by positivity) (by positivity)
  have hcov' : (J.card:ℝ)/d ≤ g^2/48 := by rw [hcard]; exact hcov.2.1
  rw [← hJ] at h5 h7 h9 h11
  refine (erase_finite S H l hm hh hH hf hu hl hq hfix hT (by linarith) hβ hb
    hk.1 hk.2.2.1 (exp_pos _) hj hη hcov.1 hcov' h1 h2 h3 hk.1.le hv.1.le
    (exp_pos _) (exp_pos _) (exp_pos _) (exp_pos _) h4 h5 h6 h7 h8 h9 h10 h11).trans ?_
  rw [hcard,hJ]
  exact erase_failure_budget hL hs (by positivity) (by linarith) (by positivity) hm''
    (by positivity) (by linarith) (by positivity) hp (by positivity)
    (by linarith [hk.2.2.2]) (by positivity) (by linarith [hv.2.2.2])
end CausalEraseGatesRaiseLinearAttentionRecall
