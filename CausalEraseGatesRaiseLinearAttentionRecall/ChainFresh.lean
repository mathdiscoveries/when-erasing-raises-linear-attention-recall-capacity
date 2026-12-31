/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.ScheduleChain
public import CausalEraseGatesRaiseLinearAttentionRecall.EpochScaled
public import CausalEraseGatesRaiseLinearAttentionRecall.ExtendWrite

/-!
# Fresh-batch tests for a causal schedule
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real



open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d m E : ℕ} {erase : Bool} {p l : ℕ → List (Fin m)}
  {a : Fin m → ℕ} (hp : ∀ n i, i ∈ (p n).toFinset ↔ a i ≤ n)
  (hj : ∀ n i, i ∈ (l n).toFinset ↔ a i = n+1)
local notation "X" => Sample r d m
local notation "M" => Matrix (Fin r) (Fin d) ℝ
local notation "S" => (fun (g : Schedule r d m) (n : ℕ) (x : X) => advance g (p n) x 0)
local notation "U" => (fun (g : Schedule r d m) (n : ℕ) (x : X) (i : Fin m) =>
  ite (a i = n+1) (Prod.snd (g i (fun j => x (Subtype.val j)))) 0)
local notation "W" => (fun (g : Schedule r d m) (n : ℕ) (x : X) (i : Fin m) =>
  ite (0 < a i ∧ a i ≤ n) (Prod.snd (g i (fun j => x (Subtype.val j)))) 0)


variable (hpl : ∀ n, ∀ i ∈ l n, ∀ j ∈ p n, j < i)
  [NeZero d] [NeZero r] (g : Schedule r d m) (hg : Admissible erase g)
  {L u δ μ s : ℝ}
local notation "J" => (fun (n : ℕ) => List.toFinset (l n))
local notation "P" => (fun (n : ℕ) => List.toFinset (p n))

omit [NeZero d] [NeZero r] in
include hg in
theorem chain_measurable (n : ℕ) : Measurable (S g n) :=
  advance_measurable g (p n) hg (fun _ => 0) measurable_const

omit [NeZero d] [NeZero r] in
include hpl in
theorem chain_fixed (n : ℕ) (x y : X) (hx : ∀ i, i ∉ J n → x i = y i) :
    S g n x = S g n y :=
  prefix_unchanged (g := g) (hpl n) y x fun i hi => hx i (by simpa using hi)

include hp hpl hg in
theorem chain_fresh (n : ℕ)
    (hu : 1 ≤ u) (hd : 10000000*u ≤ log d) (hr : 10000000*u ≤ log r)
    (he : L = log r+log d) (hm₁ : 0 < m) (hm' : log m ≤ L)
    (hδ : δ ∈ Set.Ioc (0:ℝ) (1/2)) (hμ : 1 ≤ μ)
    (hload : 2*(m:ℝ)*(L+log μ) ≤ (1-δ)*r*d) (hs : 10000*L ≤ s) :
    let m₁ := (1+δ/200)*m
    let C := (1+δ/100)*m/d
    (sampleLaw r d m).real {x | ¬ (
      (((S g n x)ᵀ*S g n x).trace) + s*(‖S g n x‖*√((((S g n x)ᵀ*S g n x).trace))) ≤ m₁ →
      (∀ i ∈ J n, ‖(S g n x).toEuclideanLin (x i).1.val‖^2 ≤ m₁/d ∧ ‖((S g n x)ᵀ).toEuclideanLin (x i).2.val‖^2 ≤ m₁/r) ∧
      ∀ i j,
        (i ∈ J n → (j ∈ J n ∨ ‖((S g n x)ᵀ).toEuclideanLin (x j).2.val‖^2 ≤ (1+δ/100)*m/r) → |⟪(x j).2.val,(S g n x).toEuclideanLin (x i).1.val⟫_ℝ| ≤ 1.5) ∧
        (i ∉ J n → j ∈ J n → ‖(S g n x).toEuclideanLin (x i).1.val - W g n x i • (x i).2.val‖^2 ≤ C →
          |⟪(x j).2.val,(S g n x).toEuclideanLin (x i).1.val⟫_ℝ| ≤ 1.5 + |W g n x i| * |⟪(x j).2.val,(x i).2.val⟫_ℝ|))} ≤
      exp (-L/10) := by
  refine epoch_scaled (J n) (S g n) (chain_measurable g hg n)
    (chain_fixed hpl g n) (W g n) ?_ ?_ hu hd hr he hm₁ hm' hδ hμ hload hs
  · intro i
    by_cases hi : 0 < a i ∧ a i ≤ n
    · simpa only [ite_eq_left hi] using (gate_measurable hg i).snd
    simp only [ite_eq_right hi,measurable_const]
  · intro x y hx
    funext i
    dsimp only
    split
    · next hi =>
        have hip := List.mem_toFinset.mp ((hp n i).mpr hi.2)
        have hh : (fun j : Set.Iic i => x j.val) = (fun j => y j.val) := by
          funext j
          exact hx j.val fun hj => (hpl n j.val (List.mem_toFinset.mp hj) i hip).not_ge j.property
        rw [hh]
    rfl

end CausalEraseGatesRaiseLinearAttentionRecall
