/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalEraseGatesRaiseLinearAttentionRecall.MatrixRoot
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Measurable fractional powers on the truncated symmetric domain
-/
public section
namespace CausalEraseGatesRaiseLinearAttentionRecall
open Filter Topology Real


open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
variable {d : ℕ}

/-- The schedule can take fractional powers without making any measurable eigenbasis choice. -/
theorem root_measurable {Ω : Type} [MeasurableSpace Ω]
    {H : Ω → Matrix (Fin d) (Fin d) ℝ} (hm : ∀ i j, Measurable (fun ω => H ω i j))
    (hH : ∀ ω, (H ω).IsHermitian) (hf : ∀ ω, √(((H ω)ᵀ*H ω).trace) ≤ 1/2)
    (p : ℝ) (i j : Fin d) :
    Measurable (fun ω => cfc (fun x : ℝ => (1-x)^p) (H ω) i j) := by
  let E := {A : Fin d → Fin d → ℝ | (Matrix.of A).IsHermitian ∧
    √(((Matrix.of A)ᵀ * Matrix.of A).trace) ≤ 1/2}
  let F : Ω → E := fun ω => ⟨fun i j => H ω i j,hH ω,hf ω⟩
  have hF : Measurable F := Measurable.subtype_mk
    (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => hm i j)
  let A := fun z : E => Matrix.of z.val
  have hc : Continuous A := continuous_matrixOf.mpr continuous_subtype_val
  have he : Continuous (fun z => cfc (fun x : ℝ => (1-x)^p) (A z)) :=
    Continuous.cfc' isCompact_Icc _ hc (fun z => spectrum_half z.property.1 z.property.2)
      root_continuous (fun z => z.property.1.isSelfAdjoint)
  exact (he.matrix_elem i j).measurable.comp hF

end CausalEraseGatesRaiseLinearAttentionRecall
