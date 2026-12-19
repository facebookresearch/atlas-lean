/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.CorrelatedCumulativeIncidence
import MathlibExt.Probability.RandomWalkTailMeasurability
import Mathlib.Tactic.NormNum

/-!
# Tests for correlated errors when fitting cumulative incidence

Concrete corollaries of `correlatedCumulativeIncidence`: the variance formula at horizon
`2`, covariance, correlation, positivity and dependence at horizons `1 < 3`, and the
constant-variance consequences at horizons `4 < 5` with period variance `2`, including an
explicit eventual `1 / 10`-bound from the convergence of consecutive correlation to `1`.

Source: A. A. King, M. Domenech de Cellès, F. M. G. Magpantay and P. Rohani,
"Avoidable errors in the modelling of outbreaks of emerging pathogens, with special reference
to Ebola", Proceedings of the Royal Society B (2015), §2 and §5(b),
https://doi.org/10.1098/rspb.2015.0347.
-/

namespace DomainsTest.Biology.Epidemiology.CorrelatedCumulativeIncidence

open MeasureTheory ProbabilityTheory Filter Topology
open MathlibExt.Probability.RandomWalkTailMeasurability (randomWalkPartialSum)
open WantedExt.Biology.CorrelatedCumulativeIncidence (correlatedCumulativeIncidence)

/-- Variance at horizon `2` is the sum of the first two period variances. -/
private theorem variance_two {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : ℕ → Ω → ℝ) (v : ℕ → ℝ)
    (hLp : ∀ u, MemLp (Y u) 2 μ) (hIndep : iIndepFun Y μ)
    (hVar : ∀ u, variance (Y u) μ = v u) (hv : ∀ u, 0 < v u) :
    variance (randomWalkPartialSum Y 2) μ = v 0 + v 1 := by
  have hThm := correlatedCumulativeIncidence μ Y v hLp hIndep hVar hv
  have h2 : variance (randomWalkPartialSum Y 2) μ = ∑ u ∈ Finset.range 2, v u :=
    hThm.1 2
  have h1 : (∑ u ∈ Finset.range 1, v u) = v 0 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add]
  have hV : (∑ u ∈ Finset.range 2, v u) = v 0 + v 1 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Finset.sum_range_succ, h1]
  rw [h2]
  exact hV

/-- Covariance at horizons `1 < 3` is the earlier cumulative variance. -/
private theorem covariance_one_three {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : ℕ → Ω → ℝ) (v : ℕ → ℝ)
    (hLp : ∀ u, MemLp (Y u) 2 μ) (hIndep : iIndepFun Y μ)
    (hVar : ∀ u, variance (Y u) μ = v u) (hv : ∀ u, 0 < v u) :
    covariance (randomWalkPartialSum Y 1) (randomWalkPartialSum Y 3) μ =
      variance (randomWalkPartialSum Y 1) μ :=
  (hThm.2.1 1 3 zero_lt_one (by norm_num)).1
  where hThm := correlatedCumulativeIncidence μ Y v hLp hIndep hVar hv

/-- The correlation value at horizons `1 < 3`. -/
private theorem corr_one_three {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : ℕ → Ω → ℝ) (v : ℕ → ℝ)
    (hLp : ∀ u, MemLp (Y u) 2 μ) (hIndep : iIndepFun Y μ)
    (hVar : ∀ u, variance (Y u) μ = v u) (hv : ∀ u, 0 < v u) :
    covariance (randomWalkPartialSum Y 1) (randomWalkPartialSum Y 3) μ /
        (Real.sqrt (variance (randomWalkPartialSum Y 1) μ) *
          Real.sqrt (variance (randomWalkPartialSum Y 3) μ)) =
      Real.sqrt (v 0 / (v 0 + v 1 + v 2)) := by
  have hThm := correlatedCumulativeIncidence μ Y v hLp hIndep hVar hv
  have hC : covariance (randomWalkPartialSum Y 1) (randomWalkPartialSum Y 3) μ /
        (Real.sqrt (variance (randomWalkPartialSum Y 1) μ) *
          Real.sqrt (variance (randomWalkPartialSum Y 3) μ)) =
      Real.sqrt ((∑ u ∈ Finset.range 1, v u) / (∑ u ∈ Finset.range 3, v u)) :=
    (hThm.2.1 1 3 zero_lt_one (by norm_num)).2.1
  have h1 : (∑ u ∈ Finset.range 1, v u) = v 0 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add]
  have h2 : (∑ u ∈ Finset.range 2, v u) = v 0 + v 1 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Finset.sum_range_succ, h1]
  have h3 : (∑ u ∈ Finset.range 3, v u) = v 0 + v 1 + v 2 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, Finset.sum_range_succ, h2]
  rw [h1, h3] at hC
  exact hC

/-- Correlation at horizons `1 < 3` is positive. -/
private theorem corrPos_one_three {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : ℕ → Ω → ℝ) (v : ℕ → ℝ)
    (hLp : ∀ u, MemLp (Y u) 2 μ) (hIndep : iIndepFun Y μ)
    (hVar : ∀ u, variance (Y u) μ = v u) (hv : ∀ u, 0 < v u) :
    0 < covariance (randomWalkPartialSum Y 1) (randomWalkPartialSum Y 3) μ /
        (Real.sqrt (variance (randomWalkPartialSum Y 1) μ) *
          Real.sqrt (variance (randomWalkPartialSum Y 3) μ)) :=
  (hThm.2.1 1 3 zero_lt_one (by norm_num)).2.2.1
  where hThm := correlatedCumulativeIncidence μ Y v hLp hIndep hVar hv

/-- Partial sums at horizons `1 < 3` are dependent. -/
private theorem indepNeg_one_three {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : ℕ → Ω → ℝ) (v : ℕ → ℝ)
    (hLp : ∀ u, MemLp (Y u) 2 μ) (hIndep : iIndepFun Y μ)
    (hVar : ∀ u, variance (Y u) μ = v u) (hv : ∀ u, 0 < v u) :
    ¬ IndepFun (randomWalkPartialSum Y 1) (randomWalkPartialSum Y 3) μ :=
  (hThm.2.1 1 3 zero_lt_one (by norm_num)).2.2.2
  where hThm := correlatedCumulativeIncidence μ Y v hLp hIndep hVar hv

/-- With period variance `2`, variance at horizon `5` is `10`. -/
private theorem variance_const_five {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : ℕ → Ω → ℝ) (v : ℕ → ℝ)
    (hLp : ∀ u, MemLp (Y u) 2 μ) (hIndep : iIndepFun Y μ)
    (hVar : ∀ u, variance (Y u) μ = v u) (hv : ∀ u, 0 < v u)
    (hconst : ∀ u, v u = 2) :
    variance (randomWalkPartialSum Y 5) μ = 10 := by
  have hThm := correlatedCumulativeIncidence μ Y v hLp hIndep hVar hv
  have hE : variance (randomWalkPartialSum Y 5) μ = (5 : ℝ) * 2 :=
    (hThm.2.2 2 (by norm_num) hconst).1 5
  rw [hE]
  norm_num

/-- With period variance `2`, consecutive correlation at horizon `5` is `√ (4 / 5)`. -/
private theorem corrConsecutive_five {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : ℕ → Ω → ℝ) (v : ℕ → ℝ)
    (hLp : ∀ u, MemLp (Y u) 2 μ) (hIndep : iIndepFun Y μ)
    (hVar : ∀ u, variance (Y u) μ = v u) (hv : ∀ u, 0 < v u)
    (hconst : ∀ u, v u = 2) :
    covariance (randomWalkPartialSum Y 4) (randomWalkPartialSum Y 5) μ /
        (Real.sqrt (variance (randomWalkPartialSum Y 4) μ) *
          Real.sqrt (variance (randomWalkPartialSum Y 5) μ)) =
      Real.sqrt (4 / 5) := by
  have hThm := correlatedCumulativeIncidence μ Y v hLp hIndep hVar hv
  have hF : covariance (randomWalkPartialSum Y 4) (randomWalkPartialSum Y 5) μ /
        (Real.sqrt (variance (randomWalkPartialSum Y 4) μ) *
          Real.sqrt (variance (randomWalkPartialSum Y 5) μ)) =
      Real.sqrt (((5 : ℝ) - 1) / 5) :=
    (hThm.2.2 2 (by norm_num) hconst).2.1 5 (by norm_num)
  have hEq : ((5 : ℝ) - 1) / 5 = 4 / 5 := by norm_num
  rw [hEq] at hF
  exact hF

/-- With period variance `2`, consecutive correlation is eventually `1 / 10`-close to `1`. -/
private theorem corr_tendsto_close {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : ℕ → Ω → ℝ) (v : ℕ → ℝ)
    (hLp : ∀ u, MemLp (Y u) 2 μ) (hIndep : iIndepFun Y μ)
    (hVar : ∀ u, variance (Y u) μ = v u) (hv : ∀ u, 0 < v u)
    (hconst : ∀ u, v u = 2) :
    ∀ᶠ t : ℕ in atTop, dist (covariance (randomWalkPartialSum Y (t - 1))
        (randomWalkPartialSum Y t) μ /
        (Real.sqrt (variance (randomWalkPartialSum Y (t - 1)) μ) *
          Real.sqrt (variance (randomWalkPartialSum Y t) μ))) 1 < 1 / 10 := by
  have hThm := correlatedCumulativeIncidence μ Y v hLp hIndep hVar hv
  have hlim : Tendsto (fun t : ℕ => covariance (randomWalkPartialSum Y (t - 1))
        (randomWalkPartialSum Y t) μ /
        (Real.sqrt (variance (randomWalkPartialSum Y (t - 1)) μ) *
          Real.sqrt (variance (randomWalkPartialSum Y t) μ))) atTop (𝓝 (1 : ℝ)) :=
    (hThm.2.2 2 (by norm_num) hconst).2.2
  have hmem : Metric.ball (1 : ℝ) (1 / 10) ∈ 𝓝 (1 : ℝ) :=
    Metric.ball_mem_nhds 1 (by norm_num)
  have hev := hlim hmem
  simpa [Metric.mem_ball] using hev

end DomainsTest.Biology.Epidemiology.CorrelatedCumulativeIncidence
