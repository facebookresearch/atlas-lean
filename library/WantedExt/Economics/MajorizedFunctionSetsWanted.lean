/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Convex.UnitIntervalMajorization
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Sets of majorized functions are compact and convex -/

@[expose] public section

open Set MeasureTheory MathlibExt.Analysis.Convex.UnitIntervalMajorization

namespace WantedExt.Economics.MajorizedFunctionSetsWanted

/-- **Sets of majorized functions are compact and convex.** Let $f : [0, 1] \to \mathbb R$ be
non-decreasing and right-continuous, and let $K$ be one of the sets of its mean-preserving
spreads $\mathrm{MPS}(f)$, of its mean-preserving contractions $\mathrm{MPC}(f)$, or, when also
$f \ge 0$ on $[0, 1]$, of its weak mean-preserving spreads $\mathrm{MPS}_w(f)$, all subsets of
$L^1([0, 1])$. Then $K$ is nonempty, convex and compact in the norm topology of $L^1$, so it has
an extreme point. Moreover, for every $g \in K$ there is a Borel probability measure
$\lambda_g$ on $L^1([0, 1])$ with $\lambda_g(\operatorname{ext} K) = 1$, for which the identity
is Bochner integrable with integral $g$.

Source: A. Kleiner, B. Moldovanu and P. Strack, "Extreme points and majorization: economic
applications", *Econometrica* 89(4) (2021), 1557–1593, Section 2, Proposition 1, with its proof
in the Appendix, https://doi.org/10.3982/ECTA18312; the assumption $f \ge 0$ for
$\mathrm{MPS}_w(f)$ is that of the source's Corollary 2. -/
theorem_wanted majorizedSets_nonempty_convex_isCompact
    {f : ℝ → ℝ} (hf : IsNondecreasingRightContinuous f) (K : Set L1UnitInterval)
    (hK : K = meanPreservingSpreads f ∨ K = meanPreservingContractions f ∨
      (K = weakMeanPreservingSpreads f ∧ ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x)) :
    K.Nonempty ∧ Convex ℝ K ∧ IsCompact K ∧ (extremePoints ℝ K).Nonempty ∧
      ∀ g ∈ K, letI : MeasurableSpace L1UnitInterval := borel L1UnitInterval
        ∃ μ : ProbabilityMeasure L1UnitInterval,
        (μ : Measure L1UnitInterval) (extremePoints ℝ K) = 1 ∧
          Integrable (fun h : L1UnitInterval => h) (μ : Measure L1UnitInterval) ∧
            ∫ h, h ∂(μ : Measure L1UnitInterval) = g

end WantedExt.Economics.MajorizedFunctionSetsWanted
