/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.AssembleSchedule
public import CausalEraseGatesRaiseLinearAttentionRecall.StageInitial
public import CausalEraseGatesRaiseLinearAttentionRecall.PathInduction

/-!
# Simultaneous batch events imply perfect recall along the constructed path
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


open MeasureTheory
variable [NeZero r] [NeZero d] {s L u δ : ℝ}
local notation "X" => Sample r d m
local notation "Mat" => Matrix (Fin r) (Fin d) ℝ


variable {E D b : ℕ} {erase : Bool} {p l : ℕ → List (Fin m)}
  {a : Fin m → ℕ} {μ c Q : ℝ} (hp : ∀ n i, i ∈ (p n).toFinset ↔ a i ≤ n)
  (hj : ∀ n i, i ∈ (l n).toFinset ↔ a i = n+1)
  (hpl : ∀ n, ∀ i ∈ l n, ∀ j ∈ p n, j < i)
  (block : Fin m → Fin b)
local notation "S" => (fun (g : Schedule r d m) (n : ℕ) (x : X) => advance g (p n) x 0)
local notation "U" => (fun (g : Schedule r d m) (n : ℕ) (x : X) (i : Fin m) =>
  ite (a i = n+1) (Prod.snd (g i (fun j => x (Subtype.val j)))) 0)
local notation "W" => (fun (g : Schedule r d m) (n : ℕ) (x : X) (i : Fin m) =>
  ite (0 < a i ∧ a i ≤ n) (Prod.snd (g i (fun j => x (Subtype.val j)))) 0)


local notation "J" => (fun (n : ℕ) => List.toFinset (l n))
local notation "P" => (fun (n : ℕ) => List.toFinset (p n))

local notation "MainSet" => List.toFinset (p 0)
local notation "Init" => (fun x => repairCut (exp (L/2-250000*u))
  (initialCorrection MainSet block ((1+δ/100)*m/d) (1-10*(δ/100)) (δ/100) D (x : Sample r d m)))
local notation "Check" => (fun (n : ℕ) (O M₁ N : X → Mat) (v : X → Fin m → ℝ) =>
  ExtensionTests MainSet (P n) (J n) M₁ N v L u δ s
    (ite (n = 0) (InitialTests MainSet Init u) (LaterTests MainSet (J (n-1)) O M₁ L u δ s)))

include hp hj in
set_option maxHeartbeats 2500000 in
theorem chain_success (g : Schedule r d m) (x : X)
    (hu : 10 ≤ u) (hd : 10000000*u ≤ log d) (hr : 10000000*u ≤ log r)
    (he : L = log r+log d) (hm : 0 < m) (hm' : log m ≤ L) (hm₀ : L-u ≤ log m)
    (hs : 0 < s) (hs' : log s ≤ u) (hδ : δ ∈ Set.Ioc (0:ℝ) (1/2))
    (ht : exp (-u) ≤ δ/100) (hE₁ : (E:ℝ)+1 ≤ exp u)
    (hz : ((E:ℝ)+2)*(2*exp (-10*u)) ≤ δ/100)
    (hE : 0 < E) (ha : ∀ i, a i ≤ E) (hf : p E = List.finRange m)
    (hi : ∀ i, i ∈ MainSet ↔ a i = 0)
    (hcount : |((MainSet).card:ℝ)-m| ≤ exp (L-62500*u))
    (hstart : S g 0 x = writesOn MainSet x)
    (hcheck : ∀ n, n < E → Check n (S g (n-1)) (S g n) (S g (n+1)) (U g n) x)
    (hfr : ∀ n, n < E →
      F (S g n x) + s*(‖S g n x‖*√(F (S g n x))) ≤ (1+δ/200)*m →
      (∀ i ∈ J n, ‖A (S g n x) x i‖^2 ≤ (1+δ/200)*m/d ∧
        ‖B (S g n x) x i‖^2 ≤ (1+δ/200)*m/r) ∧
      ∀ i j,
        (i ∈ J n → (j ∈ J n ∨ ‖B (S g n x) x j‖^2 ≤ (1+δ/100)*m/r) → |Y (S g n x) x i j| ≤ 1.5) ∧
        (i ∉ J n → j ∈ J n → ‖A (S g n x) x i-W g n x i • V x i‖^2 ≤ (1+δ/100)*m/d →
          |Y (S g n x) x i j| ≤ 1.5 + |W g n x i| * |⟪V x j,V x i⟫_ℝ|))
    (hl : (∀ i ∈ MainSet, ‖A (S g (E-1) x) x i‖^2 ≤ (1+δ/100)*m/d) →
      ∀ i ∈ MainSet, ∀ j ∈ J (E-1), Y (S g (E-1) x) x i j < 1-10*(δ/100)) :
    let τ := 1-10*(δ/100)
    let keep := fun z : Finset (Fin b) => (MainSet).filter fun k => block k ∉ z
    let Z := fun (i j : Fin m) =>
      (x j).2.val ⬝ᵥ (writesOn (keep {block i,block j}) x *ᵥ (x i).1.val)
    let G := Init x
    let M := writesOn MainSet x
    (
      (∀ i j, i ≠ j →
        |⟪(x i).1.val,(x j).1.val⟫_ℝ| ≤ √(s/d) ∧ |⟪(x i).2.val,(x j).2.val⟫_ℝ| ≤ √(s/r)) ∧
      ‖∑ j ∈ MainSet, vecMulVec (x j).1.val (x j).1.val‖ ≤ exp (log r+10*u) ∧
      ‖M‖ ≤ exp (max (log d) (log r)/2+6*u) ∧
      |((M)ᵀ*M).trace - ((MainSet).card:ℝ)| ≤ exp (L-2000000*u) ∧
      (∀ i ∈ MainSet,
        ‖(M).toEuclideanLin (x i).1.val‖ ≤ √((m:ℝ)/d)+exp (log r/2-1000*u) ∧
        ‖((M)ᵀ).toEuclideanLin (x i).2.val‖ ≤ √((m:ℝ)/r)+exp (log d/2-1000*u) ∧
        ∀ j ∈ MainSet, i ≠ j →
          |⟪(M).toEuclideanLin (x i).1.val,(M).toEuclideanLin (x j).1.val⟫_ℝ| ≤
            exp (log r-1000*u)) ∧
      (∀ i ∈ MainSet, ∀ j ∈ MainSet, |Z i j| ≤ 1.5 ∧
        |(x j).2.val ⬝ᵥ (M *ᵥ (x i).1.val) -
          ((if i = j then 1 else 0) + Z i j)| ≤ exp (-20000*u)) ∧
      ‖G‖ ≤ exp (max (log d) (log r)/2-100000*u) ∧
      (∀ l, ‖((G)ᵀ).toEuclideanLin (V x l)‖ ≤ exp (log d/2-100000*u)) ∧
      (∀ p ∈ MainSet, ‖(G).toEuclideanLin (K x p)‖ ≤ exp (log r/2-100000*u)) ∧
      (∀ p ∈ MainSet, ∀ l ∈ MainSet,
        |⟪V x l,(G).toEuclideanLin (K x p)⟫_ℝ -
          ((if p ≠ l ∧ τ ≤ Z p l then 2 else 0) -
            (if p = l ∧ Z p l ≤ -(δ/100) then 2 else 0))| ≤ exp (-100000*u))) → Perfect g x := by
  intro τ keep Z G M h
  obtain ⟨hc,hkeys,hop,hfro,himg,hsc,hgo,hgr,hgc,hgs⟩ := h
  let w := fun i => (g i (fun j => x j.val)).2
  have hinit := stage_initial (by linarith : 1 ≤ u) hδ.1.le hcount hop hfro
    (fun i hi => ⟨(himg i hi).1,(himg i hi).2.1⟩) hsc
  refine path_induct (w := w) (a := a) P J (fun n => S g n x) Z g hu hr hs hs'
    (fun i j hij => (hc i j hij).2) hδ hz hE ha (fun n _ => hp n) (fun n _ => hj n)
    hi ?_ ?_ hd he hm hm' hm₀ ht hE₁
    (fun i hi => ⟨(himg i hi).1,(himg i hi).2.2⟩) ?_ hfr ?_ hl
  · dsimp only
    rw [hf]
    rfl
  · intro i hii j hjj
    refine ⟨(hsc i hii j hjj).1,?_⟩
    have heq : Y (S g 0 x) x i j = (x j).2.val ⬝ᵥ (M *ᵥ (x i).1.val) := by
      rw [hstart]
      dsimp only
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [M,dotProduct_comm]
    dsimp only at heq ⊢
    rw [heq]
    exact (hsc i hii j hjj).2
  · rw [hstart]
    exact hinit
  intro n hn hprev
  obtain ⟨hb,h₁,h₂,h₃⟩ := hprev n le_rfl
  have hjp : Disjoint (P n) (J n) := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi₁ hi₂
    rw [hp] at hi₁
    rw [hj] at hi₂
    omega
  refine (hcheck n hn).2 n (W g n x) _ hjp hc hkeys hb h₁
    (fun j hj => (h₂ j hj).2) h₃ (path_signal (fun k => S g k x) Z) ?_ ?_
  · intro i j hij
    dsimp only
    rcases hij with h | h
    · rw [hj] at h
      simp [h]
    rw [hj] at h
    simp [h]
  cases n with
  | zero =>
    refine ⟨hgo,hgr,hgc,?_⟩
    intro i hii j hjj
    simpa only [ite_true, (hi i).mp hii,(hi j).mp hjj,and_self] using hgs i hii j hjj
  | succ n =>
    refine ⟨⟨P n,W g n x,(hprev n (by omega)).2.1⟩,(hcheck n (by omega)).1,?_⟩
    funext i j
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_one_sub_one,hi,hj]

end CausalEraseGatesRaiseLinearAttentionRecall
