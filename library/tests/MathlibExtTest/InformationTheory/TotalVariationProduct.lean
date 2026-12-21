/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TotalVariationProduct
import Mathlib.Tactic.NormNum

/-!
# Tests for the total variation distance of product measures

* Swapping the factors of two product measures, a measurable equivalence, leaves their total
  variation distance unchanged.
* For point masses on `Bool`: changing the first factor of `δ_true ⊗ δ_true` to `δ_false` moves
  it by at most `1`; three independent copies of `δ_true` and of `δ_false` are at total variation
  distance at most `3`; and their images under a constant map are at distance at most `1`, the
  distance of the point masses.
-/

open MeasureTheory
open MathlibExt.Probability.TotalVariationDistance
open MathlibExt.InformationTheory.TotalVariationProduct

namespace MathlibExtTest.InformationTheory.TotalVariationProduct

/-- Swapping the factors leaves the distance of two product measures unchanged. -/
example {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ μ' : Measure X)
    (ν ν' : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ν'] :
    totalVariationDist ((μ.prod ν).map MeasurableEquiv.prodComm)
        ((μ'.prod ν').map MeasurableEquiv.prodComm) =
      totalVariationDist (μ.prod ν) (μ'.prod ν') :=
  totalVariationDist_map_measurableEquiv _ _ _

/-- Changing the first factor of `δ_true ⊗ δ_true` to `δ_false` moves it by at most `1 + 0`. -/
example : totalVariationDist ((Measure.dirac true).prod (Measure.dirac true))
    ((Measure.dirac false).prod (Measure.dirac true)) ≤ 1 := by
  have h := totalVariationDist_prod_le (Measure.dirac true) (Measure.dirac false)
    (Measure.dirac true) (Measure.dirac true)
  simpa [totalVariationDist_dirac] using h

/-- Three copies of `δ_true` and of `δ_false` are at distance at most `3`. -/
example : totalVariationDist (Measure.pi fun _ : Fin 3 => Measure.dirac true)
    (Measure.pi fun _ : Fin 3 => Measure.dirac false) ≤ 3 := by
  have h := totalVariationDist_pi_le (fun _ : Fin 3 => Measure.dirac true)
    (fun _ : Fin 3 => Measure.dirac false)
  simpa [totalVariationDist_dirac] using h

/-- Merging `true` and `false` by a constant map can only decrease the distance `1`. -/
example : totalVariationDist ((Measure.dirac true).map fun _ : Bool => ())
    ((Measure.dirac false).map fun _ : Bool => ()) ≤ 1 := by
  have h := totalVariationDist_map_le (f := fun _ : Bool => ()) measurable_const
    (Measure.dirac true) (Measure.dirac false)
  rw [totalVariationDist_dirac] at h
  exact h

end MathlibExtTest.InformationTheory.TotalVariationProduct
