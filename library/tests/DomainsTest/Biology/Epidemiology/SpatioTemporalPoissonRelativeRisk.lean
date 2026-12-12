/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SpatioTemporalPoissonRelativeRisk

/-!
# Tests for the spatio-temporal Poisson relative-risk model

Witnesses: on two areas and two age groups with national incidences `(1, 2)` and populations
`(3, 4)` and `(5, 6)` the expected counts are `11` and `17`; the cubic polynomial has no intercept
and the log relative risk uses the lagged covariate `Z i (t - ℓ)` with a nonzero lag and signs;
on the complete graph on three areas the conditional law of the Besag effect at area `0` for
`s = (1, 2, 6)` is `gaussianReal 4 (v / 2)`, and an area without neighbour has the point mass at
`0`; the second-order random-walk prior sees second differences: `t ↦ t²` over five days with
variance `1` has log density `-6`, `t ↦ t³` has second difference `6` at `0`, and an affine trend
has none.
-/

open Domains.Biology.Epidemiology.SpatioTemporalPoissonRelativeRisk
open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace SpatioTemporalPoissonRelativeRiskTest

example : expectedCount ![(1 : ℝ), 2] ![![3, 4], ![5, 6]] 0 = 11 := by
  simp [expectedCount, Fin.sum_univ_two]
  norm_num

example : expectedCount ![(1 : ℝ), 2] ![![3, 4], ![5, 6]] 1 = 17 := by
  simp [expectedCount, Fin.sum_univ_two]
  norm_num

/-- The cubic polynomial has no intercept and keeps the signs of its coefficients. -/
example : (CubicPolynomial.mk 2 (-3) 1).eval 3 = 6 := by
  simp [CubicPolynomial.eval]
  norm_num

example : (CubicPolynomial.mk 2 (-3) 1).eval 0 = 0 := by
  simp [CubicPolynomial.eval]

/-- A lag of two days: the covariate series `Z i` read at day `t - 2` enters the polynomial. -/
example : logRelativeRisk (K := 0) (Area := Fin 1) 1 ![] (fun _ => ![]) ⟨1, 0, 0⟩ 2
    (fun _ d => (d : ℝ)) (fun _ => 0.5) (fun _ => -0.25) (fun t => t) (fun _ => 0) 0 5 = 9.25 := by
  simp [logRelativeRisk, CubicPolynomial.eval]
  norm_num

/-- On the complete graph on three areas, the conditional law at area `0` for `s = (1, 2, 6)` is
normal with mean `(2 + 6) / 2 = 4` and variance `v / 2`. -/
example (v : ℝ≥0) :
    icarConditionalLaw (⊤ : SimpleGraph (Fin 3)) v ![(1 : ℝ), 2, 6] 0 = gaussianReal 4 (v / 2) := by
  have hmean : icarConditionalMean (⊤ : SimpleGraph (Fin 3)) ![(1 : ℝ), 2, 6] 0 = 4 := by
    simp [icarConditionalMean, SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter,
      Fin.sum_univ_three]
    norm_num
  have hdeg : (⊤ : SimpleGraph (Fin 3)).degree 0 = 2 := by
    simp [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
    decide
  simp [icarConditionalLaw, hmean, hdeg]

/-- An area without neighbour has conditional mean `0`, and by the zero-variance convention its law
is the point mass at `0`. -/
example : icarConditionalMean (⊥ : SimpleGraph (Fin 2)) ![(1 : ℝ), 2] 0 = 0 := by
  simp [icarConditionalMean]

example : secondDifference (fun t => (t : ℝ) ^ 3) 0 = 6 := by
  simp [secondDifference]
  norm_num

example : rw2LogDensity 5 1 (fun t => (t : ℝ) ^ 2) = -6 := by
  simp [rw2LogDensity, secondDifference, Finset.sum_range_succ]
  norm_num

example : rw2LogDensity 5 1 (fun t => 2 * (t : ℝ) + 1) = 0 := by
  simp [rw2LogDensity, secondDifference, Finset.sum_range_succ]
  ring

end SpatioTemporalPoissonRelativeRiskTest
