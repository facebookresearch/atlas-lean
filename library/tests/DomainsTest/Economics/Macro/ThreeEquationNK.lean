/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Economics.Macro.ThreeEquationNK
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for the three-equation model

With zero policy responses and constant shocks `(1, 1/2, 3)`, the pair `(1, 2)` is stationary.
Check the policy rate, the two scalar equations, the forward system and the cost-shock loadings.
-/

open Economics MeasureTheory WantedExt.Economics.LinearRationalExpectationsSystemWanted

noncomputable section

private abbrev pt : Measure Unit := Measure.dirac ()
private abbrev info : Filtration ℕ (inferInstance : MeasurableSpace Unit) := ⊥
private def shock : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1 / 2, 3]
private def jumps : Process Unit 2 := fun _ _ => WithLp.toLp 2 ![1, 2]

private def model : ThreeEquationNK pt info where
  β := 1 / 2
  σ := 2
  κ := 1 / 2
  φπ := 0
  φx := 0
  discount := by norm_num
  elasticity := by norm_num
  slope := by norm_num
  inflationResponse := le_rfl
  gapResponse := le_rfl
  z := fun _ _ => shock
  adapted := fun _ => measurable_const
  integrable := fun _ => integrable_const _
  bounded := by
    refine ⟨‖shock‖, norm_nonneg _, ae_of_all _ fun ω t j => ?_⟩
    rw [condExp_of_stronglyMeasurable (info.le t) stronglyMeasurable_const (integrable_const _)]

example : model.nominalRate jumps 0 () = 3 := by
  norm_num [ThreeEquationNK.nominalRate, model, shock]

example : model.loading 0 1 = 1 ∧ model.loading 1 1 = -2 := by
  norm_num [ThreeEquationNK.loading, model]

-- Distinct, positive responses catch an interchange of the inflation and gap coefficients.
example :
    let m := { model with
      φπ := 3
      φx := 1
      inflationResponse := by norm_num
      gapResponse := by norm_num }
    m.nominalRate jumps 0 () = 10 ∧ m.transition 0 0 = 2 ∧ m.transition 0 1 = 1 / 2 := by
  norm_num [ThreeEquationNK.nominalRate, ThreeEquationNK.transition, model, jumps, shock]

private theorem stationary : model.IsSolution jumps := by
  refine ⟨fun _ => measurable_const, fun _ => integrable_const _, ae_of_all _ fun ω t => ?_⟩
  have h : pt[jumps (t + 1) | info t] = jumps (t + 1) :=
    condExp_of_stronglyMeasurable (info.le t) stronglyMeasurable_const (integrable_const _)
  rw [h]
  norm_num [ThreeEquationNK.nominalRate, model, shock, jumps]

example : model.forwardSolution jumps :=
  (model.isSolution_iff_forwardSolution jumps).mp stationary

end
