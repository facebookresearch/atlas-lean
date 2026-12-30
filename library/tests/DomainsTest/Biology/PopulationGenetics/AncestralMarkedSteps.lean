/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationGenetics.AncestralMarkedSteps

open WantedExt.Biology.KilledAncestralSelectionGraphWanted
open scoped NNReal ENNReal

open MeasureTheory ProbabilityTheory

example (ν : Fin 2 → ℝ≥0) :
    markedStep 0 0 ν (some 1) = (expMeasure 1).prod (Measure.dirac (Mark.idle (some 1))) := by
  simp [markedStep, clockRate, markLaw, totalRate_eq]

example (σ ϑ : ℝ≥0) (ν : Fin 2 → ℝ≥0) :
    (markedStep σ ϑ ν none).map (Prod.map id Mark.target) =
      (expMeasure 1).prod (Measure.dirac none) :=
  map_markedStep σ ϑ ν none

example (i : Fin 2) :
    markLaw 0 1 ![0, 1] (some 2) {Mark.event 2 (.mutation i 1)} = 1 / 3 := by
  rw [markLaw_event]
  · norm_num [ancestralChannelRate, totalRate_eq, Nat.choose]
  · norm_num [totalRate_eq, Nat.choose]
