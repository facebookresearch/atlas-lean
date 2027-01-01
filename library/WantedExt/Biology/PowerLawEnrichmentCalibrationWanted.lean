/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.Filter.Extr

/-! # Power-law calibration of cell-type enrichment scores -/

@[expose] public section

namespace WantedExt.Biology.PowerLawEnrichmentCalibrationWanted

open scoped BigOperators

/-- The fraction range 0.8%–25.6% used for power fitting. -/
noncomputable def lowAbundanceRange : Set ℝ := Set.Icc (1 / 125) (32 / 125)

/-- Abundances in a mixture with fraction `f` of the target and `1 - f` of the control. -/
noncomputable def twoCellMixture {C : ℕ} (target control : Fin C) (f : ℝ) : Fin C → ℝ :=
  fun k => if k = target then f else if k = control then 1 - f else 0

/-- **Power-law calibration of cell-type enrichment scores (xCell).**
The raw matrix `A` averages single-sample gene-set enrichment scores over the signatures
assigned to each cell type. Sample cohorts, signature collections, and the available
reference sources for each cell type are finite and nonempty. Each cell type has its own
available sources, and training fractions are finite with at least two distinct values.

Synthetic mixtures contain the target cell type at fraction `f` and a distinct control
at fraction `1 - f`. `rawMixture` measures enrichment on these abundance vectors.
`hLowest` selects the lowest training fraction; `hMinimumScore` requires its score to be
minimal on the training data and the separate 25% reference mixture, ensuring nonnegative
powered bases. `hShift` subtracts this baseline and divides by 5000. The supplied nonlinear
`fitPower` operation fits the shifted scores on the training fractions in 0.8%–25.6%;
`hPowerLearning` averages the fitted exponents across available sources.

`hSlopeLearning` specifies ordinary least squares with an intercept: the residual sum of
squares for regressing the power-adjusted scores on fraction is globally minimized at
slope `V₁ i`. This is the instance with an explicitly selected `regressionSource i` for
each cell type. `hReferenceRaw` records a separate 25%-target/75%-control observation in
each available source. `hReference` averages its shifted, powered, slope-scaled response
to form the uncompensated spillover diagonal, before diagonal normalization;
`hScaleLearning` takes that diagonal as `V₂ i`. All three learned parameters are positive.

The requested matrix subtracts the minimum of each raw-score row, divides by 5000, takes
the learned real power, and divides by `V₁ i * V₂ i`. The source reports approximate
linearity with abundance and a common scale after this calibration, as the empirical
motivation for subsequent spillover compensation. It supplies no quantitative error bound
or guarantee of abundance recovery; these observations are interpretation of the transform.

Source: D. Aran, Z. Hu, A. J. Butte, "xCell: digitally portraying the tissue cellular
heterogeneity landscape", Genome Biology 18 (2017), 220, Methods, "Learning parameters for
raw score transformation", "Learning the spillover compensation reference matrix", and
"Calculating scores for a mixture", step (3). https://doi.org/10.1186/s13059-017-1349-1 -/
public def_wanted calibratedScores
    (C N : ℕ) (hN : 0 < N)
    (G R : Fin C → ℕ) (hG : ∀ i, 0 < G i) (hR : ∀ i, 0 < R i)
    (signatureScore : (i : Fin C) → Fin (G i) → Fin N → ℝ)
    (A : Matrix (Fin C) (Fin N) ℝ)
    (hRaw : ∀ i j, A i j = (Finset.univ : Finset (Fin (G i))).expect
      (fun g => signatureScore i g j))
    (m : Fin C → ℝ)
    (hMinimum : ∀ i, m i = Finset.univ.inf'
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)) (A i))
    (control : Fin C → Fin C) (hControl : ∀ i, control i ≠ i)
    (trainingFractions : (i : Fin C) → Fin (R i) → Finset ℝ)
    (hTrainingFractions : ∀ i r, (trainingFractions i r : Set ℝ) ⊆ Set.Icc 0 1)
    (hFractionVariation : ∀ i r, 2 ≤ (trainingFractions i r).card)
    (hFitData : ∀ i r,
      ((trainingFractions i r : Set ℝ) ∩ lowAbundanceRange).Nonempty)
    (rawMixture : (i : Fin C) → Fin (R i) → (Fin C → ℝ) → ℝ)
    (s : (i : Fin C) → Fin (R i) → ℝ → ℝ)
    (lowestFraction referenceRaw : (i : Fin C) → Fin (R i) → ℝ)
    (hLowest : ∀ i r, lowestFraction i r ∈ trainingFractions i r ∧
      ∀ f ∈ trainingFractions i r, lowestFraction i r ≤ f)
    (hReferenceRaw : ∀ i r, referenceRaw i r =
      rawMixture i r (twoCellMixture i (control i) (1 / 4)))
    (hMinimumScore : ∀ i r,
      (∀ f ∈ trainingFractions i r,
        rawMixture i r (twoCellMixture i (control i) (lowestFraction i r)) ≤
          rawMixture i r (twoCellMixture i (control i) f)) ∧
      rawMixture i r (twoCellMixture i (control i) (lowestFraction i r)) ≤
        referenceRaw i r)
    (hShift : ∀ i r f, f ∈ trainingFractions i r → s i r f =
      (rawMixture i r (twoCellMixture i (control i) f) -
        rawMixture i r (twoCellMixture i (control i) (lowestFraction i r))) / 5000)
    (fitPower : (ℝ → ℝ) → Set ℝ → ℝ)
    (regressionSource : (i : Fin C) → Fin (R i))
    (P V₁ V₂ : Fin C → ℝ)
    (hP : ∀ i, 0 < P i) (hV₁ : ∀ i, 0 < V₁ i) (hV₂ : ∀ i, 0 < V₂ i)
    (hPowerLearning : ∀ i, P i = (Finset.univ : Finset (Fin (R i))).expect
      (fun r => fitPower (s i r) ((trainingFractions i r : Set ℝ) ∩ lowAbundanceRange)))
    (hSlopeLearning : ∀ i, ∃ a : ℝ, IsMinOn
      (fun p : ℝ × ℝ => ∑ f ∈ trainingFractions i (regressionSource i),
        ((s i (regressionSource i) f) ^ P i - (p.1 + p.2 * f)) ^ 2)
      Set.univ (a, V₁ i))
    (uncompensated : Matrix (Fin C) (Fin C) ℝ)
    (hReference : ∀ i, uncompensated i i = (Finset.univ : Finset (Fin (R i))).expect
      (fun r => ((referenceRaw i r -
        rawMixture i r (twoCellMixture i (control i) (lowestFraction i r))) / 5000) ^
          P i / V₁ i))
    (hScaleLearning : ∀ i, V₂ i = uncompensated i i) :
    {T : Matrix (Fin C) (Fin N) ℝ //
      ∀ i j, T i j = ((A i j - m i) / 5000) ^ P i / (V₁ i * V₂ i)}

/-- **Power-law calibration of cell-type enrichment scores (xCell), with supplied fits.**
This is `calibratedScores` with the fit of the line and the baseline of the reference response
left open. The raw matrix `A` averages single-sample gene-set enrichment scores over the
signatures assigned to each cell type. Sample cohorts, signature collections, and the available
reference sources for each cell type are finite and nonempty. Each cell type has its own
available sources. Its training fractions in each source form a finite subset of `[0, 1]`
with at least two distinct values, at least one of them in 0.8%–25.6%.

Synthetic mixtures contain the target cell type at fraction `f` and a distinct control
at fraction `1 - f`. `rawMixture` measures enrichment on these abundance vectors.
`hLowest` selects the lowest training fraction; `hMinimumScore` requires its score to be
minimal on the training data, as the source's minimal score is that of the mixtures with the
lowest fraction, so every shifted training score is nonnegative. `hShift` subtracts this
baseline and divides by 5000.

`fitPower` and `fitSlope` are supplied functions, and no hypothesis makes them regressions.
The value of `fitPower` stands for the power coefficient of a power function fitted to the
shifted scores on the training fractions in 0.8%–25.6%; `hPowerLearning` averages these values
across the available sources. The value of `fitSlope` stands for the slope of a line fitted to the
power-adjusted scores `(s i r f) ^ P i` of every available source `r`, as functions of the
fraction `f` on that source's training fractions; `hSlopeLearning` takes it as `V₁ i`. A constant
`fitSlope` is allowed: it can return one on constant training scores, whose least-squares slope
is zero.

`hReferenceRaw` records a separate 25%-target/75%-control observation in each available
source. `hReference` subtracts the supplied baseline `referenceBaseline i r`, which
`hReferenceBaseline` requires to be at most that observation, so that the base is
nonnegative; it divides by 5000, takes the power `P i`, divides by `V₁ i` and averages
across the available sources, giving the uncompensated spillover diagonal before diagonal
normalization. `hScaleLearning` takes that diagonal as `V₂ i`. All three learned parameters
are positive.

The source does not say how the power function or the line is fitted (the form, direction
and criterion of the power fit; the method, intercept and pooling of the line fit), nor which
score the reference response is shifted by. So `fitPower`, `fitSlope` and `referenceBaseline`
are supplied inputs. Unlike `calibratedScores`, the statement fixes neither an ordinary
least-squares slope with an intercept on one chosen source nor the lowest-fraction score as the
reference baseline. The operations receive the shifted scores as functions with the fractions
they are fitted on; `hShift` determines these functions only at the training fractions, and
`fitSlope` receives the sources in the order of their indices. The bound `hReferenceBaseline`
and the positivity of the three learned parameters are introduced here. The source learns
separate parameters for sequencing-based and microarray-based data; one instance of this
statement concerns one kind of data, with its own sources, mixtures and supplied operations.

The requested matrix subtracts the minimum of each raw-score row, divides by 5000, takes
the learned real power, and divides by `V₁ i * V₂ i`. The source reports approximate
linearity with abundance and a common scale after this calibration, as the empirical
motivation for subsequent spillover compensation. It supplies no quantitative error bound
or guarantee of abundance recovery; these observations are interpretation of the transform.

Source: D. Aran, Z. Hu, A. J. Butte, "xCell: digitally portraying the tissue cellular
heterogeneity landscape", Genome Biology 18 (2017), 220, Methods, "Learning parameters for
raw score transformation", "Learning the spillover compensation reference matrix", and
"Calculating scores for a mixture", step (3). https://doi.org/10.1186/s13059-017-1349-1 -/
public def_wanted calibratedScoresOfSuppliedFits
    (C N : ℕ) (hN : 0 < N)
    (G R : Fin C → ℕ) (hG : ∀ i, 0 < G i) (hR : ∀ i, 0 < R i)
    (signatureScore : (i : Fin C) → Fin (G i) → Fin N → ℝ)
    (A : Matrix (Fin C) (Fin N) ℝ)
    (hRaw : ∀ i j, A i j = (Finset.univ : Finset (Fin (G i))).expect
      (fun g => signatureScore i g j))
    (m : Fin C → ℝ)
    (hMinimum : ∀ i, m i = Finset.univ.inf'
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)) (A i))
    (control : Fin C → Fin C) (hControl : ∀ i, control i ≠ i)
    (trainingFractions : (i : Fin C) → Fin (R i) → Finset ℝ)
    (hTrainingFractions : ∀ i r, (trainingFractions i r : Set ℝ) ⊆ Set.Icc 0 1)
    (hFractionVariation : ∀ i r, 2 ≤ (trainingFractions i r).card)
    (hFitData : ∀ i r,
      ((trainingFractions i r : Set ℝ) ∩ lowAbundanceRange).Nonempty)
    (rawMixture : (i : Fin C) → Fin (R i) → (Fin C → ℝ) → ℝ)
    (s : (i : Fin C) → Fin (R i) → ℝ → ℝ)
    (lowestFraction referenceRaw referenceBaseline : (i : Fin C) → Fin (R i) → ℝ)
    (hLowest : ∀ i r, lowestFraction i r ∈ trainingFractions i r ∧
      ∀ f ∈ trainingFractions i r, lowestFraction i r ≤ f)
    (hReferenceRaw : ∀ i r, referenceRaw i r =
      rawMixture i r (twoCellMixture i (control i) (1 / 4)))
    (hMinimumScore : ∀ i r,
      (∀ f ∈ trainingFractions i r,
        rawMixture i r (twoCellMixture i (control i) (lowestFraction i r)) ≤
          rawMixture i r (twoCellMixture i (control i) f)))
    (hReferenceBaseline : ∀ i r, referenceBaseline i r ≤ referenceRaw i r)
    (hShift : ∀ i r f, f ∈ trainingFractions i r → s i r f =
      (rawMixture i r (twoCellMixture i (control i) f) -
        rawMixture i r (twoCellMixture i (control i) (lowestFraction i r))) / 5000)
    (fitPower : (ℝ → ℝ) → Set ℝ → ℝ)
    (fitSlope : (n : ℕ) → (Fin n → (ℝ → ℝ) × Set ℝ) → ℝ)
    (P V₁ V₂ : Fin C → ℝ)
    (hP : ∀ i, 0 < P i) (hV₁ : ∀ i, 0 < V₁ i) (hV₂ : ∀ i, 0 < V₂ i)
    (hPowerLearning : ∀ i, P i = (Finset.univ : Finset (Fin (R i))).expect
      (fun r => fitPower (s i r) ((trainingFractions i r : Set ℝ) ∩ lowAbundanceRange)))
    (hSlopeLearning : ∀ i, V₁ i = fitSlope (R i)
      (fun r => (fun f => s i r f ^ P i, (trainingFractions i r : Set ℝ))))
    (uncompensated : Matrix (Fin C) (Fin C) ℝ)
    (hReference : ∀ i, uncompensated i i = (Finset.univ : Finset (Fin (R i))).expect
      (fun r => ((referenceRaw i r - referenceBaseline i r) / 5000) ^ P i / V₁ i))
    (hScaleLearning : ∀ i, V₂ i = uncompensated i i) :
    {T : Matrix (Fin C) (Fin N) ℝ //
      ∀ i j, T i j = ((A i j - m i) / 5000) ^ P i / (V₁ i * V₂ i)}

end WantedExt.Biology.PowerLawEnrichmentCalibrationWanted
