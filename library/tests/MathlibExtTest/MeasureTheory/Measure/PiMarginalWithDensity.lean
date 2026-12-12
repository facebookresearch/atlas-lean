/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.MeasureTheory.Measure.PiMarginalWithDensity
import Mathlib.MeasureTheory.Measure.Count

/-!
# Tests for marginals of measures with densities on finite products

On `Bool × Bool`, written `Fin 2 → Bool`, with the counting measure on each factor, deleting a
coordinate sums the density over the two values of that coordinate.
-/

open MeasureTheory
open scoped ENNReal

namespace MathlibExtTest.MeasureTheory.Measure.PiMarginalWithDensity

/-- **A discrete marginal.** For every density `ρ` on `Fin 2 → Bool` with respect to the product
of counting measures, the marginal after deleting the first coordinate has density
`y ↦ ρ (false, y) + ρ (true, y)` with respect to the counting measure. -/
example (ρ : (Fin 2 → Bool) → ℝ≥0∞) :
    ((Measure.pi fun _ : Fin 2 => (Measure.count : Measure Bool)).withDensity ρ).map
        (Fin.removeNth 0) =
      (Measure.pi fun _ : Fin 1 => (Measure.count : Measure Bool)).withDensity
        fun y => ρ (Fin.insertNth 0 false y) + ρ (Fin.insertNth 0 true y) := by
  rw [Measure.map_removeNth_withDensity _ 0 (measurable_of_countable ρ)]
  congr 1
  funext y
  rw [lintegral_count, tsum_fintype, Fintype.sum_bool, add_comm]

end MathlibExtTest.MeasureTheory.Measure.PiMarginalWithDensity
