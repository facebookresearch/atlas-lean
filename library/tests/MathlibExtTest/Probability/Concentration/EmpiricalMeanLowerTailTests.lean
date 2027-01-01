/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Concentration.EmpiricalMeanLowerTail
import Mathlib.Tactic

/-!
# Tests for the lower tail of the empirical mean

* For $100$ draws of a law with variance $1$, the mean reaches $1/10$ with probability at least
  $1/(2e)$ ($\delta = 1/2$).
* For $100$ draws of a law with variance $1$, the mean reaches $1$ with probability at least
  $1/(200e)$ ($\delta = 1/200$).

The examples have no hypothesis.
-/

namespace MathlibExtTest.Probability.Concentration.EmpiricalMeanLowerTail

open MeasureTheory ProbabilityTheory MathlibExt.Probability.Concentration.EmpiricalMeanLowerTail

/-- For $100$ draws of a law with variance $1$, the mean reaches $1/10$ with probability at least
$1/(2e)$. -/
example : ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ MemLp id 2 ν ∧ ∫ x, x ∂ν = 0 ∧
    variance id ν = 1 ∧
    1 / (2 * Real.exp 1) ≤
      (Measure.pi fun _ : Fin 100 => ν).real {z | 1 / 10 ≤ (∑ i, z i) / 100} := by
  obtain ⟨ν, h1, h2, h3, h4, h5⟩ := exists_measureReal_avg_ge_of_le_half (n := 100) (σ := 1)
    (δ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hs : √(2 * ((100 : ℕ) : ℝ) * (1 / 2)) = 10 := by
    rw [show 2 * ((100 : ℕ) : ℝ) * (1 / 2) = 10 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  refine ⟨ν, h1, h2, h3, by simpa using h4, ?_⟩
  rw [hs] at h5
  convert h5 using 1
  ring

/-- For $100$ draws of a law with variance $1$, the mean reaches $1$ with probability at least
$1/(200e)$. -/
example : ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ MemLp id 2 ν ∧ ∫ x, x ∂ν = 0 ∧
    variance id ν = 1 ∧
    1 / (200 * Real.exp 1) ≤
      (Measure.pi fun _ : Fin 100 => ν).real {z | 1 ≤ (∑ i, z i) / 100} := by
  obtain ⟨ν, h1, h2, h3, h4, h5⟩ := exists_measureReal_avg_ge_of_le_half (n := 100) (σ := 1)
    (δ := 1 / 200) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hs : √(2 * ((100 : ℕ) : ℝ) * (1 / 200)) = 1 := by norm_num
  refine ⟨ν, h1, h2, h3, by simpa using h4, ?_⟩
  rw [hs] at h5
  convert h5 using 1
  · ring
  · norm_num

end MathlibExtTest.Probability.Concentration.EmpiricalMeanLowerTail
