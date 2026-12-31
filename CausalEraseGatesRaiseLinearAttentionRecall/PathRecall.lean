/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.PathStep

/-!
# Deterministic recall from the stage tests and the last rival bound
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

variable {x : Sample r d m} {I P J : Finset (Fin m)}
  {M N : Matrix (Fin r) (Fin d) ℝ} {w v : Fin m → ℝ}
  {L u δ s : ℝ} {n : ℕ}

variable {a : Fin m → ℕ} {ρ : Fin m → Fin m → ℝ}
local notation "W" => (fun (n : ℕ) (i : Fin m) => ite (0 < a i ∧ a i ≤ n) (w i) 0)
local notation "U" => (fun (n : ℕ) (i : Fin m) => ite (a i = n+1) (w i) 0)

variable [NeZero r] {E : ℕ} (P₀ J₀ : ℕ → Finset (Fin m))
    (S : ℕ → Matrix (Fin r) (Fin d) ℝ) (Z : Fin m → Fin m → ℝ)
local notation "D" => (fun (n : ℕ) (i j : Fin m) => Y (S n) x i j)
local notation "R" => (fun (n : ℕ) (i j : Fin m) => ite (n = 0)
  (ite (a i = 0 ∧ a j = 0)
    (ite (i ≠ j ∧ 1-10*(δ/100) ≤ Z i j) (2:ℝ) 0 -
      ite (i = j ∧ Z i j ≤ -(δ/100)) (2:ℝ) 0) 0)
  (ite (a i = 0 ∧ a j = n ∧ 1-10*(δ/100) ≤ D (n-1) i j) (2:ℝ) 0))

theorem path_recall (g : Schedule r d m)
    (hu : 1 ≤ u) (hr : 10000000*u ≤ log r)
    (hs : 0 < s) (hs' : log s ≤ u) (hc : ∀ i j, i ≠ j → |⟪V x i,V x j⟫_ℝ| ≤ √(s/r))
    (hδ : δ ∈ Set.Ioc (0:ℝ) (1/2)) (hz : ((E:ℝ)+2)*(2*exp (-10*u)) ≤ δ/100)
    (hE : 0 < E) (ha : ∀ i, a i ≤ E)
    (hp : ∀ n, n ≤ E → ∀ i, i ∈ P₀ n ↔ a i ≤ n)
    (hj : ∀ n, n < E → ∀ i, i ∈ J₀ n ↔ a i = n+1)
    (hi : ∀ i, i ∈ I ↔ a i = 0)
    (hf : S E = memory g x)
    (hZ : ∀ i ∈ I, ∀ j ∈ I, |Z i j| ≤ 1.5 ∧
      |D 0 i j - ((if i = j then 1 else 0)+Z i j)| ≤ exp (-20000*u))
    (h : ∀ n, n ≤ E → StageBounds x I (P₀ n) (S n) (W n) L u δ n)
    (ht : ∀ n, n < E → StageTests x I (P₀ n) (S n) (W n) L u δ s)
    (hfr : ∀ n, n < E → ∀ i j,
        (i ∈ J₀ n → (j ∈ J₀ n ∨ ‖B (S n) x j‖^2 ≤ (1+δ/100)*m/r) → |Y (S n) x i j| ≤ 1.5) ∧
        (i ∉ J₀ n → j ∈ J₀ n → ‖A (S n) x i-W n i • V x i‖^2 ≤ (1+δ/100)*m/d →
          |Y (S n) x i j| ≤ 1.5 + |W n i| * |⟪V x j,V x i⟫_ℝ|))
    (hb : ∀ n, n < E → BatchChange x (P₀ n) (J₀ n) (S n) (S (n+1)) (W n) (U n) (R n) L u)
    (hl : ∀ i ∈ I, ∀ j ∈ J₀ (E-1), D (E-1) i j < 1-10*(δ/100)) :
    Perfect g x := by
  apply trajectory_recall g x a w D Z (by linarith [hδ.1]) (by linarith [hδ.2])
    (by positivity) hz hE ha
  · intro i hi'
    have hp' := (hp E le_rfl i).mpr (ha i)
    have h₁ := ((h E le_rfl).range i hp' fun h₀ => hi'.ne' ((hi i).mp h₀)).1
    simpa [hi',ha i] using h₁
  · intro i j
    rw [hf,score_inner,real_inner_comm]
  · intro i j hi₁ hj₁
    obtain ⟨a₀,b₀⟩ := hZ i ((hi i).mpr hi₁) j ((hi j).mpr hj₁)
    exact ⟨a₀,b₀.trans (exp_le_exp.mpr (by linarith))⟩
  · intro n hn
    exact path_fresh hu hr hs hs' hc (hp n hn.le) (hj n hn) (h n hn.le) (ht n hn) (hfr n hn)
  · intro n hn i j hi' hj'
    have hu₁ (k) (hk : a k ≤ n+1) : k ∈ P₀ n ∪ J₀ n := by
      rw [Finset.mem_union,hp n hn.le,hj n hn]
      omega
    exact path_step hu hr hs hs' hc (h n hn.le) (hb n hn)
      i (hu₁ i hi') j (hu₁ j hj') hi'
  · intro i j hi' hj'
    exact hl i ((hi i).mpr hi') j ((hj (E-1) (by omega) j).mpr (by omega))

end CausalEraseGatesRaiseLinearAttentionRecall
