/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.GeneralizationBounds.Aggregation

/-!
# Tests for the aggregation problems

A canonical basis vector selects its dictionary element, the three weight sets are nested, and
the oracle risk over the empty set of weights is `0`.
-/

open MeasureTheory

namespace CSLibExt.MachineLearning.GeneralizationBounds

variable {X : Type*} {M : ℕ}

-- The combination with the `j`-th canonical basis vector is the `j`-th dictionary element.
example (f : Fin M → X → ℝ) (j : Fin M) : dictionaryCombination f (Pi.single j 1) = f j := by
  simp

-- Model-selection weights are convex weights, and convex weights are linear weights.
example : modelSelectionWeights M ⊆ convexWeights M := by
  rintro _ ⟨j, rfl⟩
  refine ⟨fun i => ?_, by simp⟩
  by_cases h : i = j
  · subst h; simp
  · simp [h]

example : convexWeights M ⊆ linearWeights M := Set.subset_univ _

-- At a point the combination is the weighted sum of the dictionary's values.
example (f : Fin M → X → ℝ) (θ : Fin M → ℝ) (x : X) :
    dictionaryCombination f θ x = ∑ j, θ j * f j x := by
  simp [Fintype.linearCombination_apply, Finset.sum_apply]

-- Unit weights on the dictionary `x ↦ x`, `x ↦ 2x` give `x ↦ 3x`.
example :
    dictionaryCombination (M := 2) (X := ℝ) ![id, fun x => 2 * x] ![1, 1] = fun x => 3 * x := by
  funext x
  simp [Fintype.linearCombination_apply, Fin.sum_univ_two]
  ring

-- Over the empty set of weights the oracle risk is `0`.
example [MeasurableSpace X] (P : Measure (X × ℝ)) [IsProbabilityMeasure P]
    (f : Fin M → X → ℝ) : oracleRisk P f ∅ = 0 := by
  simp [oracleRisk]

end CSLibExt.MachineLearning.GeneralizationBounds
