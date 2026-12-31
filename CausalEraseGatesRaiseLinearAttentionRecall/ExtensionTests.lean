/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.Stage

/-!
# Conditional estimates for one extension of the schedule
-/
@[expose] public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Real
open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
variable {r d m : ℕ}
local notation "K" => (fun (x : Sample r d m) i => Subtype.val (Prod.fst (x i)))
local notation "V" => (fun (x : Sample r d m) i => Subtype.val (Prod.snd (x i)))
local notation "A" => (fun (M : Matrix (Fin r) (Fin d) ℝ) (x : Sample r d m) i =>
  Matrix.toEuclideanLin M (K x i))
local notation "B" => (fun (M : Matrix (Fin r) (Fin d) ℝ) (x : Sample r d m) i =>
  Matrix.toEuclideanLin (Matrix.transpose M) (V x i))
local notation "F" => (fun (M : Matrix (Fin r) (Fin d) ℝ) => Matrix.trace (Matrix.transpose M*M))
local notation "Y" => (fun (M : Matrix (Fin r) (Fin d) ℝ) (x : Sample r d m) i j =>
  inner ℝ (V x j) (A M x i))


local notation "X" => Sample r d m
local notation "Mat" => Matrix (Fin r) (Fin d) ℝ

/-- For the projected values in J, test the energy floor and overlaps with other processed values under the stage, coherence, dimension and slack conditions. -/
abbrev ProjectedTests (N : Mat) (x : X) (J : Finset (Fin m)) (u s L : ℝ) : Prop :=
  log d ≤ log r →
  (∀ i j, i ≠ j → |⟪V x i,V x j⟫_ℝ| ≤ √(s/r)) →
  ∀ (I P : Finset (Fin m)) (w : Fin m → ℝ) (δ : ℝ),
    δ ∈ Set.Ioc (0:ℝ) (1/2) → J ⊆ P → StageTests x I P N w L u δ s →
    (∀ j, j ∈ J → exp (log d-20*u) ≤ ‖B N x j‖^2) ∧
    ∀ j, j ∈ J → ∀ t, t ∈ P → j ≠ t → |⟪B N x j,B N x t⟫_ℝ| ≤ exp (log d/2+30*u)

/-- Test the new projected values and require the batch update estimates whenever the incoming bounds, fresh observations and correction test hold. -/
abbrev ExtensionTests (I P J : Finset (Fin m)) (M N : X → Mat)
    (v : X → Fin m → ℝ) (L u δ s : ℝ) (pre : X → (Fin m → Fin m → ℝ) → Prop) (x : X) : Prop :=
    ProjectedTests (N x) x J u s L ∧
    ∀ (n : ℕ) (w : Fin m → ℝ) (ρ : Fin m → Fin m → ℝ),
      Disjoint P J →
      (∀ i j, i ≠ j → |⟪K x i,K x j⟫_ℝ| ≤ √(s/d) ∧ |⟪V x i,V x j⟫_ℝ| ≤ √(s/r)) →
      ‖Finset.sum I (fun j => Matrix.vecMulVec (WithLp.ofLp (K x j)) (WithLp.ofLp (K x j)))‖ ≤ exp (log r+10*u) →
      StageBounds x I P (M x) w L u δ n → StageTests x I P (M x) w L u δ s →
      (∀ j, j ∈ J → ‖B (M x) x j‖^2 ≤ (1+δ/200)*m/r) →
      (∀ i j,
        (i ∈ J → (j ∈ J ∨ ‖B (M x) x j‖^2 ≤ (1+δ/100)*m/r) → |Y (M x) x i j| ≤ 1.5) ∧
        (i ∉ J → j ∈ J → ‖A (M x) x i-w i • V x i‖^2 ≤ (1+δ/100)*m/d →
          |Y (M x) x i j| ≤ 1.5 + |w i| * |⟪V x j,V x i⟫_ℝ|)) →
      (∀ i j, |ρ i j| ≤ 2) → (∀ i j, i ∈ J ∨ j ∈ J → ρ i j = 0) →
      pre x ρ → BatchChange x P J (M x) (N x) w (v x) ρ L u

/-- The initial correction has small operator and image norms and approximates the prescribed main scores. -/
abbrev InitialTests (I : Finset (Fin m)) (G : X → Mat) (u : ℝ) (x : X)
    (ρ : Fin m → Fin m → ℝ) : Prop :=
      ‖G x‖ ≤ exp (max (log d) (log r)/2-100000*u) ∧
      (∀ i, ‖B (G x) x i‖ ≤ exp (log d/2-100000*u)) ∧
      (∀ i, i ∈ I → ‖A (G x) x i‖ ≤ exp (log r/2-100000*u)) ∧
      ∀ i, i ∈ I → ∀ j, j ∈ I → |Y (G x) x i j-ρ i j| ≤ exp (-100000*u)

/-- For a later batch, use the earlier state for the flags and the current state for the projected values of the preceding batch. -/
abbrev LaterTests (I J : Finset (Fin m)) (O M : X → Mat)
    (L u δ s : ℝ) (x : X) (ρ : Fin m → Fin m → ℝ) : Prop :=
      (∃ P w, StageTests x I P (O x) w L u δ s) ∧
      ProjectedTests (M x) x J u s L ∧
      ρ = fun i j => if i ∈ I ∧ j ∈ J ∧ 1-10*(δ/100) ≤ Y (O x) x i j then 2 else 0

end CausalEraseGatesRaiseLinearAttentionRecall
