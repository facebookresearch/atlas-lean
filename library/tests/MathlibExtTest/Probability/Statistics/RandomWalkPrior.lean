/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.RandomWalkPrior
import Mathlib.Tactic.NormNum

/-!
# Tests for the first-order random-walk prior

The density at a concrete point, computed from the definition and from the matrix form; its
invariance under a common shift; `Q 1 = 0` for the path graph on three vertices; the constant
density on a single coordinate; and the improper prior on three coordinates.
-/

open Real MeasureTheory Matrix ProbabilityTheory

namespace MathlibExtTest.Probability.Statistics.RandomWalkPrior

/-- With precision `2` at `x = (0, 1, 3)`: `2 ^ (2 / 2) * exp (-(2 / 2) * ((1 - 0)² + (3 - 1)²))
= 2 * exp (-5)`. -/
example : randomWalkPriorDensity 2 2 ![0, 1, 3] = 2 * exp (-5) := by
  rw [randomWalkPriorDensity]
  simp [Fin.sum_univ_two]
  norm_num

/-- The matrix form gives the same value. -/
example : randomWalkPriorDensity 2 2 ![0, 1, 3] =
    2 ^ ((2 : ℕ) / 2 : ℝ) * exp (-(2 / 2) * ((![0, 1, 3] : Fin 3 → ℝ) ⬝ᵥ
      ((SimpleGraph.pathGraph 3).lapMatrix ℝ *ᵥ ![0, 1, 3]))) :=
  randomWalkPriorDensity_eq_lapMatrix 2 2 ![0, 1, 3]

/-- Shifting every coordinate by `c` leaves the density at `2 * exp (-5)`. -/
example (c : ℝ) : randomWalkPriorDensity 2 2 (fun i => (![0, 1, 3] : Fin 3 → ℝ) i + c) =
    2 * exp (-5) := by
  rw [randomWalkPriorDensity_add_const, randomWalkPriorDensity]
  simp [Fin.sum_univ_two]
  norm_num

/-- `Q 1 = 0` for the structure matrix on three coordinates (Mathlib's lemma). -/
example : (SimpleGraph.pathGraph 3).lapMatrix ℝ *ᵥ 1 = 0 :=
  SimpleGraph.lapMatrix_mulVec_one_eq_zero ℝ _

/-- With one coordinate (`n = 0`) the density is the constant `1`. -/
example (τ : ℝ) (x : Fin 1 → ℝ) : randomWalkPriorDensity 0 τ x = 1 := by
  simp [randomWalkPriorDensity]

/-- The prior with precision `1` on three coordinates is improper. -/
example : ¬ Integrable (randomWalkPriorDensity 2 1) :=
  not_integrable_randomWalkPriorDensity one_pos

end MathlibExtTest.Probability.Statistics.RandomWalkPrior
