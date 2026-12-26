/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FixedWidthPrefixOptimality
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace InformationTheory

private def fourWeights (z : ℝ) (i : Fin 4) : ℝ :=
  if i = 0 then 1 else if i = 3 then z else 3

-- The break point is 4, not twice the minimum weight (which is only 2).
-- At z = 4 fixed width ties its competitor; above 4 it is strictly beaten.
example (z : ℝ) (hz : 3 ≤ z) :
    (∀ L : Fin 4 → ℕ, (∑ i, 1 / (2 : ℝ)^(L i)) ≤ 1 →
      (∑ i, fourWeights z i * ((2 : ℕ) : ℝ)) ≤
        ∑ i, fourWeights z i * (L i : ℝ)) ↔ z ≤ 4 := by
  calc
    _ ↔ fourWeights z 3 ≤ fourWeights z 0 + fourWeights z 1 := by
      apply fixed_width_optimal_iff (X := Fin 4) 1 (by decide) (fourWeights z) 0 1 3
      · decide
      · decide
      · decide
      · norm_num [fourWeights]
      · intro i
        fin_cases i <;> norm_num [fourWeights]; linarith
      · intro i hi
        fin_cases i <;> norm_num [fourWeights] at *; linarith
      · intro i
        fin_cases i <;> norm_num [fourWeights] <;> linarith
    _ ↔ _ := by norm_num [fourWeights]

end InformationTheory
