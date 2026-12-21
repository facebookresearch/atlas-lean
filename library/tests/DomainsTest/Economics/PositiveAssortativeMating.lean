/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.PositiveAssortativeMating
import DomainsTest.Economics.AcceptanceCurse

/-!
# Positive assortative mating in a market with linear signal densities

In the market of `DomainsTest.Economics.AcceptanceCurse`, let both sides accept exactly the signals
`s ≥ 1/2`, reservation-signal strategies with constant, hence nondecreasing, thresholds. The
marriage probability formula then gives the integral of the spouse kernel in closed form, and the
spouse of a man of type `2` is stochastically at least as large as the spouse of a man of type `1`.
-/

namespace DomainsTest.Economics.PositiveAssortativeMating

open MeasureTheory Set Domains.Economics.MarriageMarketWithNoisySignals
  DomainsTest.Economics.AcceptanceCurse

/- The spouse kernel of the threshold-`1/2` profiles: partner type `x`, own type `y`. -/
private noncomputable def k (x y : ℝ) : ℝ :=
  (1 - cumulativeDensity pop.signalLower pop.signalDensity (1 / 2) y) *
    (1 - cumulativeDensity pop.signalLower pop.signalDensity (1 / 2) x) * pop.density x

-- The marriage probability formula, with its left side computed from the closed form of the
-- acceptance probability: the kernel integrates to `(1/2 + (y - 3/2)/8) / 2`.
private theorem integral_k {y : ℝ} (hy : y ∈ pop.types) :
    ∫ x in pop.types, k x y = (1 / 2 + (y - 3 / 2) / 8) / 2 := by
  have h := (positive_assortative_mating_of_isReservationProfile market
    (isReservationProfile_above half_mem) (isReservationProfile_above half_mem)
    monotoneOn_const monotoneOn_const).1 y hy
  refine h.symm.trans ?_
  change ∫ θ in Icc (1 / 2 : ℝ) 1,
    acceptanceProbability pop pop (above (1 / 2)) θ y * pop.marginal θ = _
  simp only [acceptanceProbability_above_half, marginal_pop, mul_one]
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
    ENNReal.toReal_ofReal (by norm_num)]
  ring

-- Positive assortative mating between the types `1 < 2` of men.
example (x : ℝ) :
    (∫ t in pop.types ∩ Iic x, k t 2) / (∫ t in pop.types, k t 2) ≤
      (∫ t in pop.types ∩ Iic x, k t 1) / ∫ t in pop.types, k t 1 := by
  have h1 : (1 : ℝ) ∈ pop.types := ⟨by norm_num [pop], by norm_num [pop]⟩
  have h2 : (2 : ℝ) ∈ pop.types := ⟨by norm_num [pop], by norm_num [pop]⟩
  exact (positive_assortative_mating_of_isReservationProfile market
    (isReservationProfile_above half_mem) (isReservationProfile_above half_mem)
    monotoneOn_const monotoneOn_const).2.1 1 h1 2 h2 one_lt_two
    (lt_of_lt_of_eq (by norm_num) (integral_k h2).symm)
    (lt_of_lt_of_eq (by norm_num) (integral_k h1).symm) x

end DomainsTest.Economics.PositiveAssortativeMating
