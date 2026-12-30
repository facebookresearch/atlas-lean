/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Probability.Combinatorics.DawsonSankoffHunter

open MeasureTheory ProbabilityTheory Finset

namespace MathlibExtTest.Probability.Combinatorics.DawsonSankoffHunter

open MathlibExt.Probability.Combinatorics.UnionBounds

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

example (A : Fin 1 → Set Ω) (hA : ∀ i, MeasurableSet (A i)) :
    (((3 : ℕ) : ℝ) * ∑ i, μ.real (A i) - ∑ i, ∑ j, μ.real (A i ∩ A j)) / 2 ≤
      μ.real (⋃ i, A i) := by
  simpa using dawsonSankoff_lower_bound μ A hA 1 (by decide)

example (A : Fin 2 → Set Ω) (hA : ∀ i, MeasurableSet (A i)) :
    μ.real (⋃ i, A i) ≤ μ.real (A 0) + μ.real (A 1) - μ.real (A 1 ∩ A 0) := by
  have h := hunter_upper_bound μ A hA (fun _ : Fin 1 => (0 : Fin 2)) (by
    intro i
    fin_cases i
    decide)
  simpa [Fin.sum_univ_succ] using h

end MathlibExtTest.Probability.Combinatorics.DawsonSankoffHunter
