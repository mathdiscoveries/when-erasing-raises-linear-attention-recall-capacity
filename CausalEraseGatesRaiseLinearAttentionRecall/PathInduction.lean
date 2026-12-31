/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.PathRecall

/-!
# Propagating all prefix tests before applying the recall theorem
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

omit [NeZero r] in
theorem path_signal (i j : Fin m) : |R n i j| ≤ 2 := by
  dsimp only
  split_ifs <;> norm_num

theorem path_induct [NeZero d] (g : Schedule r d m)
    (hu : 10 ≤ u) (hr : 10000000*u ≤ log r)
    (hs : 0 < s) (hs' : log s ≤ u) (hc : ∀ i j, i ≠ j → |⟪V x i,V x j⟫_ℝ| ≤ √(s/r))
    (hδ : δ ∈ Set.Ioc (0:ℝ) (1/2)) (hz : ((E:ℝ)+2)*(2*exp (-10*u)) ≤ δ/100)
    (hE : 0 < E) (ha : ∀ i, a i ≤ E)
    (hp : ∀ n, n ≤ E → ∀ i, i ∈ P₀ n ↔ a i ≤ n)
    (hj : ∀ n, n < E → ∀ i, i ∈ J₀ n ↔ a i = n+1)
    (hi : ∀ i, i ∈ I ↔ a i = 0)
    (hf : S E = memory g x)
    (hZ : ∀ i ∈ I, ∀ j ∈ I, |Z i j| ≤ 1.5 ∧
      |D 0 i j - ((if i = j then 1 else 0)+Z i j)| ≤ exp (-20000*u))

    (hd : 10000000*u ≤ log d) (he : L = log r+log d)
    (hm : 0 < m) (hm' : log m ≤ L) (hm₀ : L-u ≤ log m)
    (ht : exp (-u) ≤ δ/100) (hE₁ : (E:ℝ)+1 ≤ exp u)
    (hmain : ∀ i ∈ I,
        ‖A (writesOn I x) x i‖ ≤ √((m:ℝ)/d)+exp (log r/2-1000*u) ∧
        ∀ j ∈ I, i ≠ j →
          |⟪A (writesOn I x) x i,A (writesOn I x) x j⟫_ℝ| ≤ exp (log r-1000*u))
    (hinit : StageBounds x I I (S 0) 0 L u δ 0)
    (hfr : ∀ n, n < E →
      F (S n) + s*(‖S n‖*√(F (S n))) ≤ (1+δ/200)*m →
      (∀ i ∈ J₀ n, ‖A (S n) x i‖^2 ≤ (1+δ/200)*m/d ∧
        ‖B (S n) x i‖^2 ≤ (1+δ/200)*m/r) ∧
      ∀ i j,
        (i ∈ J₀ n → (j ∈ J₀ n ∨ ‖B (S n) x j‖^2 ≤ (1+δ/100)*m/r) → |Y (S n) x i j| ≤ 1.5) ∧
        (i ∉ J₀ n → j ∈ J₀ n → ‖A (S n) x i-W n i • V x i‖^2 ≤ (1+δ/100)*m/d →
          |Y (S n) x i j| ≤ 1.5 + |W n i| * |⟪V x j,V x i⟫_ℝ|))
    (hb : ∀ n, n < E → (∀ k, k ≤ n →
      StageBounds x I (P₀ k) (S k) (W k) L u δ k ∧
      StageTests x I (P₀ k) (S k) (W k) L u δ s ∧
      (∀ i ∈ J₀ k, ‖A (S k) x i‖^2 ≤ (1+δ/200)*m/d ∧
        ‖B (S k) x i‖^2 ≤ (1+δ/200)*m/r) ∧
      ∀ i j,
        (i ∈ J₀ k → (j ∈ J₀ k ∨ ‖B (S k) x j‖^2 ≤ (1+δ/100)*m/r) → |Y (S k) x i j| ≤ 1.5) ∧
        (i ∉ J₀ k → j ∈ J₀ k → ‖A (S k) x i-W k i • V x i‖^2 ≤ (1+δ/100)*m/d →
          |Y (S k) x i j| ≤ 1.5 + |W k i| * |⟪V x j,V x i⟫_ℝ|)) →
      BatchChange x (P₀ n) (J₀ n) (S n) (S (n+1)) (W n) (U n) (R n) L u)
    (hl : (∀ i ∈ I, ‖A (S (E-1)) x i‖^2 ≤ (1+δ/100)*m/d) →
      ∀ i ∈ I, ∀ j ∈ J₀ (E-1), D (E-1) i j < 1-10*(δ/100)) :
    Perfect g x := by
  have hu₁ : 1 ≤ u := by linarith
  have hsub (n) (hn : n ≤ E) : I ⊆ P₀ n := fun i hii =>
    (hp n hn i).mpr (by rw [(hi i).mp hii]; omega)
  have htests (n) (hn : n ≤ E) (h : StageBounds x I (P₀ n) (S n) (W n) L u δ n) :
      StageTests x I (P₀ n) (S n) (W n) L u δ s :=
    stage_tests hu hd hr he hm hm' hm₀ ht hδ.2 hs hs'
      (by linarith [(Nat.cast_le.mpr hn : (n:ℝ) ≤ E)]) (hsub n hn) h hmain
  have hstep (n) (hn : n < E) (h : ∀ k, k ≤ n →
      StageBounds x I (P₀ k) (S k) (W k) L u δ k) :
      BatchChange x (P₀ n) (J₀ n) (S n) (S (n+1)) (W n) (U n) (R n) L u := by
    refine hb n hn fun k hk => ?_
    have h₁ := htests k (by omega) (h k hk)
    exact ⟨h k hk,h₁,hfr k (by omega) h₁.fresh⟩
  have hall (n) (hn : n ≤ E) : StageBounds x I (P₀ n) (S n) (W n) L u δ n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero =>
        have h₀ : P₀ 0 = I := by ext i; rw [hp 0 hn,hi i,Nat.le_zero]
        have hw : W 0 = 0 := by
          ext i
          rw [Pi.zero_apply]
          exact ite_eq_right (by omega)
        rw [h₀,hw]
        exact hinit
      | succ n =>
        have h₀ := ih n (by omega) (by omega)
        have h₁ := htests n (by omega) h₀
        obtain ⟨h₂,h₃⟩ := hfr n hn h₁.fresh
        have h₄ : Disjoint (P₀ n) (J₀ n) :=
          Finset.disjoint_left.mpr fun i hip hij => by
            rw [hp n (by omega)] at hip
            rw [hj n hn] at hij
            omega
        have h₅ : P₀ (n+1) = P₀ n ∪ J₀ n := by
          ext i
          rw [hp _ hn,Finset.mem_union,hp n (by omega),hj n hn]
          omega
        rw [h₅,← path_weight]
        exact stage_next hu₁ hs hs' h₀ h₁ (hsub n (by omega)) h₄ hc h₂ h₃
          (hstep n hn fun k _ => ih k (by omega) (by omega))
          (path_signal S Z)
  exact path_recall P₀ J₀ S Z g hu₁ hr hs hs' hc hδ hz hE ha hp hj hi hf hZ hall
    (fun n hn => htests n hn.le (hall n hn.le))
    (fun n hn => (hfr n hn (htests n hn.le (hall n hn.le)).fresh).2)
    (fun n hn => hstep n hn fun k _ => hall k (by omega))
    (hl (htests (E-1) (by omega) (hall _ (by omega))).main)

end CausalEraseGatesRaiseLinearAttentionRecall
