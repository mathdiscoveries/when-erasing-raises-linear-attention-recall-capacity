/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.MainReady
public import CausalEraseGatesRaiseLinearAttentionRecall.StageOperator
public import CausalEraseGatesRaiseLinearAttentionRecall.EpochScaled

/-!
# Deterministic bounds for the memory and the two kinds of batch update
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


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

/-- Deterministic bounds after n repair batches on the processed indices P.
I is the main set. The weights are zero on I and outside P. The column
estimate subtracts the self write and the score envelope is needed only
when the value dimension is at least the key dimension. -/
structure StageBounds (x : Sample r d m) (I P : Finset (Fin m))
    (M : Matrix (Fin r) (Fin d) ℝ) (w : Fin m → ℝ) (L u δ : ℝ) (n : ℕ) : Prop where
  zero : ∀ i, i ∈ I ∨ i ∉ P → w i = 0
  range : ∀ i ∈ P, i ∉ I → 4 ≤ w i ∧ w i ≤ exp (log d/2-30000*u)
  frob : |√(F M)-√m| ≤ ((n:ℝ)+1)*exp (L/2-1000*u)
  op : ‖M‖ ≤ exp (max (log d) (log r)/2+6*u)+n*exp (max (log d) (log r)/2-10000*u)
  col : ∀ i ∈ P, ‖A M x i-w i • V x i‖ ≤
    √((1+δ/200)*m/d)+((n:ℝ)+1)*exp (log r/2-1000*u)
  row : ∀ i ∈ P, ‖B M x i‖ ≤ √((1+δ/200)*m/r)+((n:ℝ)+1)*exp (log d/2-1000*u)
  moved : ∀ i ∈ I, ‖A M x i-A (writesOn I x) x i‖ ≤ n*exp (log r/2-10000*u)
  scores : log d ≤ log r → ∀ i ∈ P, ∀ j ∈ P,
    |Y M x i j| ≤ 10*((n:ℝ)+1)*(1+if i = j then w i else 0)

/-- Tests used at the start of a batch. The quantities allowed to
depend on the batch count in StageBounds have been bounded uniformly.
Only main columns need the pairwise overlap test. -/
structure StageTests (x : Sample r d m) (I P : Finset (Fin m))
    (M : Matrix (Fin r) (Fin d) ℝ) (w : Fin m → ℝ) (L u δ s : ℝ) : Prop where
  low : exp (L/2-2*u) ≤ √(F M)
  high : √(F M) ≤ exp (L/2+u)
  op : ‖M‖ ≤ exp (max (log d) (log r)/2+10*u)
  fresh : F M + s*(‖M‖*√(F M)) ≤ (1+δ/200)*m
  col : ∀ i ∈ P, ‖A M x i-w i • V x i‖^2 ≤ (1+δ/100)*m/d
  row : ∀ i ∈ P, ‖B M x i‖^2 ≤ (1+δ/100)*m/r
  main : ∀ i ∈ I, ‖A M x i‖^2 ≤ (1+δ/100)*m/d
  overlap : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → |⟪A M x i,A M x j⟫_ℝ| ≤ exp (log r-50*u)
  off : log d ≤ log r → ∀ i ∈ P, ∀ j ∈ P, i ≠ j ∨ i ∈ I → |Y M x i j| ≤ exp (5*u)
  diag : log d ≤ log r → ∀ i ∈ P, |Y M x i i| ≤ exp (5*u)*(1+w i)

/-- Error bounds common to the two batch mechanisms. The new weights v
vanish off J. The score error is measured after removing the contribution
of the new self write. Only an old diagonal may use its weight allowance. -/
structure BatchChange (x : Sample r d m) (P J : Finset (Fin m))
    (M N : Matrix (Fin r) (Fin d) ℝ) (w v : Fin m → ℝ)
    (ρ : Fin m → Fin m → ℝ) (L u : ℝ) : Prop where
  zero : ∀ i ∉ J, v i = 0
  range : ∀ i ∈ J, 4 ≤ v i ∧ v i ≤ exp (log d/2-30000*u)
  frob : √(F (N-M)) ≤ exp (L/2-10000*u)
  op : ‖N‖ ≤ ‖M‖ + exp (max (log d) (log r)/2-10000*u)
  col : ∀ i ∈ P ∪ J, ‖A N x i-A M x i-v i • V x i‖ ≤ exp (log r/2-10000*u)
  row : ∀ i ∈ P ∪ J, ‖B N x i‖ ≤ ‖B M x i‖ + exp (log d/2-10000*u)
  score : ∀ i ∈ P ∪ J, ∀ j ∈ P ∪ J,
    |Y N x i j-v i*⟪V x j,V x i⟫_ℝ-(Y M x i j-ρ i j)| ≤
      exp (-500*u)*(1+if i = j then w i else 0)
end CausalEraseGatesRaiseLinearAttentionRecall
