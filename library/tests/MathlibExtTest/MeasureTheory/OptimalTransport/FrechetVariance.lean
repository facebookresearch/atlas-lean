/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.OptimalTransport.FrechetVariance
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.UnitInterval

/-! # Tests for the Fréchet variance -/

open MeasureTheory Set
open scoped ENNReal NNReal unitInterval

open MathlibExt.MeasureTheory.OptimalTransport.FrechetVariance
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein

namespace MathlibExtTest.MeasureTheory.OptimalTransport.FrechetVariance

-- A Dirac mass on the unit interval has Fréchet variance zero.
example (x : I) : frechetVariance (diracProba x) = 0 :=
  (frechetVariance_eq_zero_iff _).2 ⟨x, rfl⟩

-- On the unit interval, a measure that is not a Dirac mass has positive Fréchet variance.
example (π : ProbabilityMeasure I) (hπ : ∀ x, π ≠ diracProba x) : 0 < frechetVariance π :=
  pos_iff_ne_zero.2 fun h => by
    obtain ⟨x, hx⟩ := (frechetVariance_eq_zero_iff π).1 h
    exact hπ x hx

-- The unit interval has diameter at most one, so every Fréchet variance there is at most one.
example (π : ProbabilityMeasure I) : frechetVariance π ≤ 1 := by
  refine (frechetVariance_le_ediam_sq π).trans ?_
  have h : Metric.ediam (univ : Set I) ≤ 1 := by
    refine Metric.ediam_le fun x _ y _ => ?_
    rw [edist_dist, ENNReal.ofReal_le_one, Subtype.dist_eq, Real.dist_eq, abs_le]
    constructor <;> linarith [x.2.1, x.2.2, y.2.1, y.2.2]
  calc Metric.ediam (univ : Set I) ^ 2 ≤ 1 ^ 2 := by gcongr
    _ = 1 := one_pow 2

-- On the real line, which is not compact, the variance is still the squared Wasserstein-2
-- distance to the nearest Dirac mass.
example (π : ProbabilityMeasure ℝ) :
    frechetVariance π = ⨅ α : ℝ, wasserstein 2 π (diracProba α) ^ 2 :=
  frechetVariance_eq_iInf_wasserstein π

-- Doubling all distances of the real line multiplies the Fréchet variance by four.
example (π : ProbabilityMeasure ℝ) :
    frechetVariance (π.map (DilationEquiv.mulLeft (2 : ℝ) two_ne_zero)) =
      4 * frechetVariance π := by
  have hr : (2 : ℝ≥0) = Dilation.ratio (DilationEquiv.mulLeft (2 : ℝ) two_ne_zero) :=
    Dilation.ratio_unique_of_dist_ne_zero (x := 0) (y := 1) (by norm_num) (by norm_num)
  rw [frechetVariance_map_dilationEquiv, ← hr]
  norm_num

-- The Fréchet variance is continuous on the probability measures of the unit interval.
example : Continuous (frechetVariance : ProbabilityMeasure I → ℝ≥0∞) :=
  continuous_frechetVariance

end MathlibExtTest.MeasureTheory.OptimalTransport.FrechetVariance
