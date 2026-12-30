/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationDynamics.HarvestedLogisticGamma

/-! Tests for the harvested stochastic logistic model: a parameter set, the drift rescaling,
the existence threshold, the Gamma parameters, and the near-zero exponent on each side of
`γ² = 1`. -/

open Set

namespace DomainsTest.Biology.PopulationDynamics.HarvestedLogisticGamma

open Domains.Biology.PopulationDynamics.HarvestedLogisticGamma
open Domains.Biology.PopulationDynamics.HarvestedLogisticGamma.Params

/-- `r = 1`, `K = 1`, `λ = 0`, `ε = 1`: admissible, with `γ = 1`. -/
noncomputable def P : Params := { r := 1, K := 1, lam := 0, eps := 1 }

theorem admissible_P : P.Admissible :=
  ⟨by norm_num [P], by norm_num [P], by norm_num [P], by norm_num [P], by norm_num [P]⟩

/-- Its rescaled noise is `γ = 1`. -/
theorem gamma_P : P.gamma = 1 := by
  rw [Params.gamma]; norm_num [P]

/-- The harvested net rate is `r₁ = 1` and capacity `K₁ = 1` here. -/
theorem r1_K1_P : P.r1 = 1 ∧ P.K1 = 1 := by
  constructor
  · norm_num [Params.r1, P]
  · norm_num [Params.K1, P]

/-- The drift matches its harvested form. -/
theorem drift_P (x : ℝ) : P.drift x = P.r1 * x * (1 - x / P.K1) :=
  P.drift_eq admissible_P x

/-- With `ε = 1`, `r − λ = 1`, the stationary density exists iff `1 < 2`, so it exists. -/
theorem statExists_P : P.gamma ^ 2 < 2 := by
  rw [statExists_iff admissible_P]; norm_num [P]

/-- The Gamma parameters at `γ = 1`: shape `1`, scale `1/2`, mode `0`. -/
theorem params_at_one :
    shape 1 = 1 ∧ scale 1 = 1 / 2 ∧ mode 1 = 0 := by
  refine ⟨by norm_num [shape], by norm_num [scale], ?_⟩
  rw [mode]; norm_num

/-- For `γ² = 1/4 < 1` the near-zero exponent is positive (`6`). -/
theorem exponent_pos_small : 0 < 2 / (1 / 2 : ℝ) ^ 2 - 2 :=
  statDensity_exponent_pos (by norm_num) (by norm_num)

/-- The density at `γ = 1` is the Gamma density of shape `1` and rate `2`. -/
theorem gammaPDF_P {y : ℝ} (hy : 0 ≤ y) :
    statDensity 1 (normConst 1) y = ProbabilityTheory.gammaPDFReal (shape 1) (1 / scale 1) y :=
  statDensity_eq_gammaPDFReal one_ne_zero hy

/-- It solves the stationary Fokker–Planck equation in zero-flux form. -/
theorem stationary_P (M : ℝ) : IsStationaryDensity 1 (statDensity 1 M) :=
  isStationaryDensity_statDensity one_ne_zero M

/-- It integrates to one on the positive half-line. -/
theorem normalised_P :
    ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (statDensity 1 (normConst 1) y) = 1 :=
  lintegral_statDensity_eq_one one_pos (by norm_num)

/-- At `γ² = 2` no zero-flux solution is integrable near the origin. -/
theorem no_stationary_at_two (M : ℝ) (hM : M ≠ 0) :
    ¬ MeasureTheory.IntegrableOn (statDensity (Real.sqrt 2) M) (Set.Ioo (0 : ℝ) 1) := by
  refine not_integrableOn_statDensity_of_ge (by positivity) ?_ hM
  rw [Real.sq_sqrt (by norm_num)]

/-- For `γ² = 3/2 > 1` the near-zero exponent is negative. -/
theorem exponent_neg_large : 2 / (Real.sqrt (3 / 2)) ^ 2 - 2 < 0 := by
  refine statDensity_exponent_neg ?_
  rw [Real.sq_sqrt (by norm_num)]; norm_num

end DomainsTest.Biology.PopulationDynamics.HarvestedLogisticGamma
