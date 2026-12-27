/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.LocalizedComplexity

/-!
# Localized-complexity tests

Closed checks for the required empty-slice convention and for the population and empirical
second-moment restrictions.
-/

namespace Cslib.MachineLearning.Complexity

open MeasureTheory

variable {X : Type*} [MeasurableSpace X]

example (P : Measure X) (r : ℝ) :
    populationSecondMomentSlice P (∅ : Set (X → ℝ)) r = ∅ := by
  simp [populationSecondMomentSlice]

example {n : ℕ} (S : Fin n → X) (r : ℝ) :
    empiricalSecondMomentSlice (∅ : Set (X → ℝ)) S r = ∅ := by
  simp [empiricalSecondMomentSlice]

example {n : ℕ} : gaussianComplexity (∅ : Set (Fin n → ℝ)) = 0 := by
  simp [gaussianComplexity, gaussianSupCorr]

example (P : Measure X) (n : ℕ) (r : ℝ) :
    populationLocalizedRademacher P (∅ : Set (X → ℝ)) n r = 0 := by
  simp [populationLocalizedRademacher, populationSecondMomentSlice,
    Cslib.MachineLearning.Rademacher.sampleValues,
    Cslib.MachineLearning.Rademacher.rademacherComplexity,
    Cslib.MachineLearning.Rademacher.supCorr]

example {n : ℕ} (S : Fin n → X) (r : ℝ) :
    empiricalLocalizedGaussian (∅ : Set (X → ℝ)) S r = 0 := by
  simp [empiricalLocalizedGaussian, empiricalSecondMomentSlice,
    Cslib.MachineLearning.Rademacher.sampleValues, gaussianComplexity, gaussianSupCorr]

end Cslib.MachineLearning.Complexity
