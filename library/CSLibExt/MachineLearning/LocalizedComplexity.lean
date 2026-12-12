/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.RademacherGeneralization
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Localized Rademacher and Gaussian complexities

For a class `F` of real-valued functions, localization keeps only the functions whose population or
empirical second moment is at most a radius `r`. This file defines the population and empirical
localized Rademacher and Gaussian complexities of those slices.

The Rademacher definitions reuse `Rademacher.rademacherComplexity` and
`Rademacher.sampleValues`. The Gaussian counterpart averages the same correlation supremum against
independent standard normal coordinates. All four localized definitions use the normalization
`1 / n`, and the supremum of an empty slice is `0` through `Real.sSup_empty`.

These are the definitions in Bartlett, Bousquet and Mendelson, *Local Rademacher complexities*,
Annals of Statistics 33 (2005), Sections 2–3, and Wainwright, *High-Dimensional Statistics*,
Cambridge University Press (2019), Chapters 13–14.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.Complexity

open MeasureTheory ProbabilityTheory

/-- The population-second-moment slice
`{f ∈ F | ∫ x, (f x)² ∂P ≤ r}` of a real-valued function class. -/
noncomputable def populationSecondMomentSlice {X : Type*} [MeasurableSpace X]
    (P : Measure X) (F : Set (X → ℝ)) (r : ℝ) : Set (X → ℝ) :=
  {f ∈ F | ∫ x, (f x) ^ 2 ∂P ≤ r}

/-- The empirical-second-moment slice
`{f ∈ F | (1 / n) * ∑ i, (f (S i))² ≤ r}` of a real-valued function class on a sample `S`. -/
def empiricalSecondMomentSlice {X : Type*} (F : Set (X → ℝ)) {n : ℕ}
    (S : Fin n → X) (r : ℝ) : Set (X → ℝ) :=
  {f ∈ F | (n : ℝ)⁻¹ * ∑ i, (f (S i)) ^ 2 ≤ r}

/-- The correlation `∑ i, gᵢ aᵢ` of a vector `a` with Gaussian coefficients `g`. -/
noncomputable def gaussianCorr {n : ℕ} (g a : Fin n → ℝ) : ℝ :=
  ∑ i, g i * a i

/-- The supremum `sup_{a ∈ A} ∑ i, gᵢ aᵢ` of the Gaussian correlations over `A`.
It is `0` when `A` is empty, by the convention for `sSup` on the reals. -/
noncomputable def gaussianSupCorr {n : ℕ} (A : Set (Fin n → ℝ)) (g : Fin n → ℝ) : ℝ :=
  sSup (gaussianCorr g '' A)

/-- The empirical Gaussian complexity
`(1 / n) * 𝔼_g[sup_{a ∈ A} ∑ i, gᵢ aᵢ]` of a set of vectors, where the coordinates of `g` are
independent standard normal random variables. -/
noncomputable def gaussianComplexity {n : ℕ} (A : Set (Fin n → ℝ)) : ℝ :=
  (n : ℝ)⁻¹ * ∫ g, gaussianSupCorr A g
    ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)

/-- The population localized Rademacher complexity
`𝔼_S R({(f(S i))ᵢ | f ∈ F, ∫ x, (f x)² ∂P ≤ r})` at sample size `n`. -/
noncomputable def populationLocalizedRademacher {X : Type*} [MeasurableSpace X]
    (P : Measure X) (F : Set (X → ℝ)) (n : ℕ) (r : ℝ) : ℝ :=
  ∫ S, Rademacher.rademacherComplexity
      (Rademacher.sampleValues (populationSecondMomentSlice P F r) S)
    ∂(Measure.pi fun _ : Fin n => P)

/-- The population localized Gaussian complexity
`𝔼_S G({(f(S i))ᵢ | f ∈ F, ∫ x, (f x)² ∂P ≤ r})` at sample size `n`. -/
noncomputable def populationLocalizedGaussian {X : Type*} [MeasurableSpace X]
    (P : Measure X) (F : Set (X → ℝ)) (n : ℕ) (r : ℝ) : ℝ :=
  ∫ S, gaussianComplexity
      (Rademacher.sampleValues (populationSecondMomentSlice P F r) S)
    ∂(Measure.pi fun _ : Fin n => P)

/-- The empirical localized Rademacher complexity
`R({(f(S i))ᵢ | f ∈ F, (1 / n) * ∑ i, (f(S i))² ≤ r})` of a class on a sample `S`. -/
noncomputable def empiricalLocalizedRademacher {X : Type*} (F : Set (X → ℝ)) {n : ℕ}
    (S : Fin n → X) (r : ℝ) : ℝ :=
  Rademacher.rademacherComplexity
    (Rademacher.sampleValues (empiricalSecondMomentSlice F S r) S)

/-- The empirical localized Gaussian complexity
`G({(f(S i))ᵢ | f ∈ F, (1 / n) * ∑ i, (f(S i))² ≤ r})` of a class on a sample `S`. -/
noncomputable def empiricalLocalizedGaussian {X : Type*} (F : Set (X → ℝ)) {n : ℕ}
    (S : Fin n → X) (r : ℝ) : ℝ :=
  gaussianComplexity
    (Rademacher.sampleValues (empiricalSecondMomentSlice F S r) S)

end Cslib.MachineLearning.Complexity
