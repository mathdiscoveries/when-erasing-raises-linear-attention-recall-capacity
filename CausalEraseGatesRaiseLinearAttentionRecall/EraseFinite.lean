/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.BatchGateRange
public import CausalEraseGatesRaiseLinearAttentionRecall.EraseTotal
public import CausalEraseGatesRaiseLinearAttentionRecall.FreshBatchScore
public import CausalEraseGatesRaiseLinearAttentionRecall.BatchNoise

/-!
# Joint finite bounds on an erase epoch
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d m T : ℕ} [NeZero d] [NeZero r] {δ s η β a U : ℝ}
    (S : Sample r d m → Matrix (Fin r) (Fin d) ℝ)
    (H : Sample r d m → Matrix (Fin d) (Fin d) ℝ)
    (l : List (Fin m))
    (hm : Measurable S) (hh : Measurable H)
    (hH : ∀ x, (H x).IsHermitian) (hf : ∀ x, √(((H x)ᵀ*H x).trace) ≤ η)
    (hu : η ≤ 1/2) (hl : l.Nodup) (hq : l.length = T)
    (hfix : ∀ x y, (∀ i ∉ l, y i = x i) → H y = H x ∧ S y = S x)
    (hT : 0 < T) (hs : 8 ≤ s) (hβ : β = s^2*d*(η/T)) (hb : 2*β ≤ 1)
    (hd : 0 < δ) (hsd : s ≤ d*δ^2) (ha : 0 < a)
local notation "p₀" => (4*exp (-s/4) + (√2*exp (-s/4) + √2*exp (-s/4)))
local notation "k" => (fun (x : Sample r d m) i => Prod.fst (x i))
local notation "v" => (fun (x : Sample r d m) j => Prod.snd (x j))
local notation "C" => (4 * exp (-s/4) *
  (((d:ℝ)*(d+2)/2 + (d:ℝ)/2*√d)*(3*√d)))

variable {J : Finset (Fin m)} {g t c e u Z R : ℝ}
include hm hh hH hf hu hl hq hfix hT hs hβ hb hd hsd ha in
set_option maxHeartbeats 1600000 in
/-- The simultaneous tests for one full erase epoch. The score bound
keeps the exact factor multiplying the signed correction on old queries. -/
theorem erase_finite (hj : l.toFinset = J)
    (hη : 0 ≤ η) (hg : 128 ≤ g) (hcov : (J.card:ℝ)/d ≤ g^2/48)
    (h₀ : 2*β*(δ*U)*(2*1) ≤ a/4)
    (h₁ : (T:ℝ)*((2*β*(δ*U)*(2*1))^2 + p₀*(2*U)^2) ≤ (a/4)^2)
    (h₂ : (T:ℝ)*((2*β*(δ*U)*(2*δ))^2 + p₀*(2*U)^2) ≤ (a*δ/4)^2)
    (hA : 0 ≤ R) (hR : 0 ≤ Z)
    (ht : 0 < t) (hb' : 0 < c) (he' : 0 < e) (hu' : 0 < u)
    (h1 : 1 ≤ t/4) (h2 : (Fintype.card J : ℝ) ≤ (t/4)^2)
    (h3 : Z ≤ c/4)
    (h4 : Fintype.card J * Z^2 + Fintype.card J * (2*exp (-(r:ℝ)*Z^2/2)) ≤ (c/4)^2)
    (h5 : R ≤ e/4) (h6 : Fintype.card J * R^2 ≤ (e/4)^2)
    (h7 : Z*R ≤ u/4)
    (h8 : Fintype.card J * (Z*R)^2 +
      Fintype.card J * (2*exp (-(r:ℝ)*Z^2/2)*R^2) ≤ (u/4)^2) :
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
    let p₁ := exp (1-s) * exp (5/16)
    let p₂ := (exp (1-s) + Fintype.card J * (2*exp (-(r:ℝ)*Z^2/2))) * exp (5/16)
    (sampleLaw r d m).real {x | ¬ ∀ i j,
      let y := if i ∈ J then (v x i).val else 0
      let z := if i ∈ J then score x (S x) i j else
        (1-β/d)^T*(score x (S x) i j - score x (S x*H x) i j)
      let err := if i ∈ J then δ*(E*U) + 2*β*(δ*U) else a*δ*s + 2*T*U*(d*C)
      √(((Y x-S x)ᵀ*(Y x-S x)).trace) ≤ E*√(((S x)ᵀ*S x).trace) + 4*(t*s) ∧
      ‖Y x‖ ≤ ‖S x‖ + 4*(t*s) ∧
      ‖((Y x)ᵀ).toEuclideanLin (v x j).val‖ ≤ ‖((S x)ᵀ).toEuclideanLin (v x j).val‖ + 4*(c*s+2) ∧
      ‖(Y x).toEuclideanLin (k x i).val - (S x).toEuclideanLin (k x i).val - (4:ℝ) • y‖ ≤
        ‖S x‖*E + 4*(e*s+E) ∧
      (‖((S x)ᵀ).toEuclideanLin (v x j).val‖ ≤ U →
        |score x (Y x) i j - 4*⟪(v x j).val,y⟫_ℝ - z| ≤ err + 4*(u*s+2*R+E))} ≤
      (J.card*(4*exp (-s/4)) + 4*(d+d : ℝ)*exp (-s)) +
      (m*(m*(2*((exp (1-s) + T*p₀)*exp (5/16)))) +
      (Fintype.card J*(m*(2*exp (-(d:ℝ)*δ^2/2) + 2*exp (-(d:ℝ)*δ^2/2))) +
      (m*(Fintype.card J*(2*exp (-(d:ℝ)*R^2/2))) + m*(m*(p₁ + (p₂ + (p₁ + p₂))))))) := by
  let _ := sampleLaw_probability r d m
  intro A K f b X Y score E p₁ p₂
  let V := g*s + (J.card:ℝ)/d
  have hB : 0 ≤ 2*β := by rw [hβ]; positivity
  have hloc (x y) (h : ∀ i ∉ J, x i = y i) : H x = H y ∧ S x = S y :=
    hfix y x (fun i hi => h i (by rwa [← hj,List.mem_toFinset]))
  have hK : Measurable K := measurable_const.sub
    (product_root_measurable hh hH (fun x => (hf x).trans hu) β T)
  have hK' (x y) (h : ∀ i ∉ J, x i = y i) : K x = K y := by
    simp only [K,A,(hloc x y h).1]
  have hgate := batch_gate_range H J hh hH hf hu (fun x y h => (hloc x y h).1) hT hs hβ hb
  have hcov' : (sampleLaw r d m).real {x | ¬
      ‖∑ i ∈ J, vecMulVec (k x i).val (k x i).val‖ ≤ V} ≤ 4*(d+d : ℝ)*exp (-s) :=
    (measureReal_mono (fun _ hx => (lt_of_not_ge hx).le) (measure_ne_top _ _)).trans
      (keys_operator J hg hcov s)
  have hold := old_product_all S H l hm hh hH hf hu hl hq hfix hT hs hβ hb hd hsd ha h₀ h₁ h₂
  have hnew := fresh_batch_score K hK hK' hl hj S hm (fun x y h => (hloc x y h).2) hd.le hB V
  have hnoise := batch_noise K hK hK' hl hj hB V hA hR ht hb' he' hu' h1 h2 h3 h4 h5 h6 h7 h8 s
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (failure_pair (failure_pair hgate hcov') (failure_pair hold (failure_pair hnew hnoise)))
  intro x hx h
  obtain ⟨⟨hr,hc⟩,ho,hn,hw⟩ := h
  apply hx
  intro i j y z err
  let P := (l.map (X x)).prod
  let w := fun a : J => ((((l.drop (l.idxOf a.val+1)).map (X x)).prod)ᵀ).toEuclideanLin
    (k x a.val).val
  let W := ∑ a : J, vecMulVec (v x a.val).val (w a).ofLp
  let b' := fun t => b x (k x t)
  have hclip (i) : b' i ∈ Set.Icc (0:ℝ) 1 := erase_clipped K x i
  have hp : ‖P‖ ≤ 1 := product_contraction (k x) b' l (fun i _ => hclip i)
  have hd' : ‖P-1‖ ≤ E :=
    subproduct_norm (k x) b' J hB (fun i _ => hclip i) hr hc l hl hj.subset
  have hy : Y x = S x*P + (4:ℝ) • W := batch_dynamics hl hj x b' (S x)
  rw [hy]
  obtain ⟨hw₁,hw₂,hw₃,hw₄⟩ := hw hr hc i j
  refine ⟨erase_total_frob (S x) W P ((product_frobenius_change _ _).trans
      (mul_le_mul_of_nonneg_right hd' (Real.sqrt_nonneg _))) hw₁.le,
    erase_total_operator (S x) W P hp hw₁.le,erase_total_row (S x) W P hp _ hw₂.le,
    erase_total_column (S x) W P hd' _ y hw₃.le,fun hj' =>
    erase_total_score (S x) W P (k x i) (v x j) y ?_ hw₄.le⟩
  unfold z err
  split
  · next hi =>
      refine (hn ⟨i,hi⟩ hr hc j).trans ?_
      change δ*(E*‖((S x)ᵀ).toEuclideanLin (v x j).val‖) +
        2*β*(δ*‖((S x)ᵀ).toEuclideanLin (v x j).val‖) ≤ _
      have hE : 0 ≤ E := Real.sqrt_nonneg _
      gcongr
  · next hi =>
      exact (ho i j (by rwa [← hj,List.mem_toFinset] at hi) hj').le
end CausalEraseGatesRaiseLinearAttentionRecall
