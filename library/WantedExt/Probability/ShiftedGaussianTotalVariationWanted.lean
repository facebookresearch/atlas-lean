/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.TotalVariationDistance
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.TotalVariationDistance

namespace WantedExt.Probability.ShiftedGaussianTotalVariationWanted

/-- **Exact total-variation distance between shifted real Gaussians.** For `σ > 0` and `h ∈ ℝ`,
let `Φ(t) = cdf (gaussianReal 0 1) t` be the standard normal cumulative distribution function.
The total-variation distance (supremum of `|μ(B) - ν(B)|` over measurable `B`) between `N(0, σ²)`
and `N(h, σ²)` is `2Φ(|h|/(2σ)) - 1`; equivalently the total-variation (`L¹`) norm is
`4Φ(|h|/(2σ)) - 2`; and for `h > 0` the supremum is attained at the half-line `[h/2, ∞)`.
Gaussian laws are probability measures, so no further hypotheses are needed.

Sources: E. Torgersen, _Comparison of Statistical Experiments_, Cambridge University Press,
1991, Section 7.5, https://doi.org/10.1017/CBO9780511666353; A. B. Tsybakov, _Introduction to
Nonparametric Estimation_, Springer, 2009, Chapter 2, Section 2.4,
https://doi.org/10.1007/b13794. -/
theorem_wanted totalVariationDist_gaussianReal_shift (σ h : ℝ) (hσ : 0 < σ) :
    totalVariationDist (gaussianReal 0 (σ ^ 2).toNNReal)
      (gaussianReal h (σ ^ 2).toNNReal)
      = 2 * cdf (gaussianReal 0 1) (|h| / (2 * σ)) - 1
    ∧ tvDist (gaussianReal 0 (σ ^ 2).toNNReal)
      (gaussianReal h (σ ^ 2).toNNReal)
      = 4 * cdf (gaussianReal 0 1) (|h| / (2 * σ)) - 2
    ∧ (0 < h →
      |((gaussianReal 0 (σ ^ 2).toNNReal) (Set.Ici (h / 2))).toReal
        - ((gaussianReal h (σ ^ 2).toNNReal) (Set.Ici (h / 2))).toReal|
        = totalVariationDist (gaussianReal 0 (σ ^ 2).toNNReal)
          (gaussianReal h (σ ^ 2).toNNReal))

end WantedExt.Probability.ShiftedGaussianTotalVariationWanted
