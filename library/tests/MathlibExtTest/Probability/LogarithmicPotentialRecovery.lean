/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LogarithmicPotentialRecovery

/-!
# Point-mass recovery

For a unit atom at the origin the distributional Laplacian pairs with a test function
as minus twice pi times evaluation at the origin, including when that value is nonzero.
-/

open MeasureTheory WantedExt.Probability.LogarithmicPotential
open scoped ENNReal

example (φ : TestFunction (⊤ : TopologicalSpace.Opens ℂ) ℝ ⊤) :
    (∫ z, (logarithmicPotential (Measure.dirac (0 : ℂ)) z).toReal *
      Laplacian.laplacian (φ : ℂ → ℝ) z) = -(2 * Real.pi) * φ 0 := by
  have hm : (∫⁻ w, ENNReal.ofReal (Real.log (1 + ‖w‖)) ∂Measure.dirac (0 : ℂ)) < ⊤ := by
    simp
  simpa using ((logarithmicPotential_recovers_measure (Measure.dirac (0 : ℂ)) hm).2.2.1 φ).1
