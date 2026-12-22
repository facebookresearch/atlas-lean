/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GaussKuzminSymmetryReverseSymmetricOfEqGaussKuzminAtLength

/-!
# Tests for reversal symmetry from agreement at a fixed length

These corollaries exercise shorter strings, exact length, and the empty string in
`MetaMathlibExt.reverse_symmetric_of_eq_gaussKuzmin_at_length`.
-/

open MeasureTheory MetaMathlibExt

example (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ a : List ℕ, (∀ x ∈ a, 0 < x) → a.length = 3 →
      μ (cfCylinder a) = ENNReal.ofReal (gaussKuzminMass a)) :
    μ (cfCylinder [1, 2]) = μ (cfCylinder [2, 1]) := by
  simpa using reverse_symmetric_of_eq_gaussKuzmin_at_length μ 3 (by decide) hμ
    [1, 2] (by simp) (by decide)

example (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ a : List ℕ, (∀ x ∈ a, 0 < x) → a.length = 3 →
      μ (cfCylinder a) = ENNReal.ofReal (gaussKuzminMass a)) :
    μ (cfCylinder [1, 2, 3]) = μ (cfCylinder [3, 2, 1]) := by
  simpa using reverse_symmetric_of_eq_gaussKuzmin_at_length μ 3 (by decide) hμ
    [1, 2, 3] (by simp) (by decide)

example (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ a : List ℕ, (∀ x ∈ a, 0 < x) → a.length = 1 →
      μ (cfCylinder a) = ENNReal.ofReal (gaussKuzminMass a)) :
    μ (cfCylinder ([] : List ℕ)) = μ (cfCylinder ([] : List ℕ).reverse) ∧
      μ (cfCylinder [2]) = μ (cfCylinder [2].reverse) := by
  constructor
  · exact reverse_symmetric_of_eq_gaussKuzmin_at_length μ 1 (by decide) hμ
      [] (by simp) (by decide)
  · exact reverse_symmetric_of_eq_gaussKuzmin_at_length μ 1 (by decide) hμ
      [2] (by simp) (by decide)
