/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Kernel.Basic

@[expose] public section

/-!
# The Rossi-Hansberg–Wright urban growth model

E. Rossi-Hansberg and M. L. J. Wright, "Urban structure and growth", *Review of Economic
Studies* 74 (2007), no. 2, 597–624, doi:10.1111/j.1467-937X.2007.00432.x, build a growth model
whose cities trade commuting costs against a local external effect. The published version is used
here.

This module states the model of §2: the city of §2.1, pp. 601–602; the firm and its external
effect in §2.2, pp. 602–603; the household in §2.3, pp. 603–604; and the property developer in
§2.4, p. 605. What is not stated here: the developer's maximisation itself, only its objective
and constraint set; the equilibrium definition of §2.5; Propositions 1 and 2; and everything
from §3 on, which sibling pages carry.

A city is monocentric: production happens at the central business district, every resident
occupies one unit of land around it, and commuting costs `τ` per unit of distance in units of
the city's output. Rents make residents indifferent across locations and vanish at the edge, so
in a city of radius `z̄` the rent at distance `z` is `R z = τ (z̄ - z)`; a city of population `Ñ`
has radius `(Ñ/π)^(1/2)`, since the land between `z` and `z + dz` measures `2π z dz`.
-/

namespace Domains.Economics.Urban.UrbanGrowthModel

open MeasureTheory intervalIntegral

/-- The radius of a city of population `Ñ`, each resident occupying one unit of land, intended
for `0 ≤ Ñ`. Source: §2.1, p. 602. -/
noncomputable def cityRadius (N : ℝ) : ℝ := (N / Real.pi) ^ (1 / 2 : ℝ)

/-- The rent at distance `z` from the centre of a city of radius `z̄`, at commuting cost `τ` per
unit of distance: `R z = τ (z̄ - z)`, which vanishes at the edge. Source: §2.1, p. 602. -/
noncomputable def rent (τ zb z : ℝ) : ℝ := τ * (zb - z)

/-- The constant `b = 2 π^(-1/2) τ / 3` of the source. Source: §2.1, p. 602. -/
noncomputable def costConstant (τ : ℝ) : ℝ := 2 * Real.pi ^ (-(1 : ℝ) / 2) * τ / 3

/-- Total rents in a city of radius `z̄`, the source's `TR = ∫₀^z̄ 2π z R(z) dz`.
Source: §2.1, p. 602. -/
noncomputable def totalRents (τ zb : ℝ) : ℝ := ∫ z in (0 : ℝ)..zb, 2 * Real.pi * z * rent τ zb z

/-- Total commuting costs in a city of radius `z̄`, the source's `TCC = ∫₀^z̄ 2π z τ z dz`.
Source: §2.1, p. 602. -/
noncomputable def totalCommutingCosts (τ zb : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..zb, 2 * Real.pi * z * (τ * z)

/-- Total rents in a city of radius `z̄` are `π τ z̄³ / 3`. -/
theorem totalRents_eq (τ zb : ℝ) : totalRents τ zb = Real.pi * τ * zb ^ 3 / 3 := by
  have h : ∀ z : ℝ, 2 * Real.pi * z * rent τ zb z
      = 2 * Real.pi * τ * zb * z - 2 * Real.pi * τ * z ^ 2 := by
    intro z; simp only [rent]; ring
  simp only [totalRents, h]
  rw [intervalIntegral.integral_sub]
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_id, integral_pow]
    simp
    ring
  · exact (intervalIntegral.intervalIntegrable_id).const_mul _
  · exact ((intervalIntegral.intervalIntegrable_pow 2)).const_mul _

/-- Total commuting costs in a city of radius `z̄` are `2 π τ z̄³ / 3`. -/
theorem totalCommutingCosts_eq (τ zb : ℝ) :
    totalCommutingCosts τ zb = 2 * Real.pi * τ * zb ^ 3 / 3 := by
  have h : ∀ z : ℝ, 2 * Real.pi * z * (τ * z) = 2 * Real.pi * τ * z ^ 2 := by
    intro z; ring
  simp only [totalCommutingCosts, h]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp
  ring

/-- Commuting costs are twice the rents, in a city of any radius. -/
theorem totalCommutingCosts_eq_two_mul_totalRents (τ zb : ℝ) :
    totalCommutingCosts τ zb = 2 * totalRents τ zb := by
  rw [totalCommutingCosts_eq, totalRents_eq]; ring

/-- The cube of the radius of a city of population `Ñ ≥ 0` is `Ñ^(3/2) π^(-3/2)`. -/
theorem cityRadius_cube (N : ℝ) (hN : 0 ≤ N) :
    cityRadius N ^ 3 = N ^ (3 / 2 : ℝ) * Real.pi ^ (-(3 : ℝ) / 2) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hneg : Real.pi ^ (-(3 : ℝ) / 2) = (Real.pi ^ ((3 : ℝ) / 2))⁻¹ := by
    rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg hpi.le]
  rw [cityRadius, ← Real.rpow_natCast ((N / Real.pi) ^ (1 / 2 : ℝ)) 3,
    ← Real.rpow_mul (by positivity), Real.div_rpow hN hpi.le, hneg, div_eq_mul_inv]
  norm_num

/-- Total rents in a city of population `Ñ ≥ 0` are `(b/2) Ñ^(3/2)`, the source's displayed
value. Source: §2.1, p. 602. -/
theorem totalRents_cityRadius (τ N : ℝ) (hN : 0 ≤ N) :
    totalRents τ (cityRadius N) = costConstant τ / 2 * N ^ (3 / 2 : ℝ) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  rw [totalRents_eq, cityRadius_cube N hN, costConstant]
  rw [show -(3 : ℝ) / 2 = -(1 : ℝ) / 2 + -1 by norm_num, Real.rpow_add hpi]
  rw [Real.rpow_neg_one]
  field_simp

/-- Total commuting costs in a city of population `Ñ ≥ 0` are `b Ñ^(3/2)`, the source's
displayed value. Source: §2.1, p. 602. -/
theorem totalCommutingCosts_cityRadius (τ N : ℝ) (hN : 0 ≤ N) :
    totalCommutingCosts τ (cityRadius N) = costConstant τ * N ^ (3 / 2 : ℝ) := by
  rw [totalCommutingCosts_eq_two_mul_totalRents, totalRents_cityRadius τ N hN]
  ring

/-- Each resident of a city of population `Ñ > 0` pays `3 b Ñ^(1/2) / 2` in rents and commuting
costs together, the source's remark after `TCC`. Source: §2.1, p. 602. -/
theorem perResident_cost (τ N : ℝ) (hN : 0 < N) :
    (totalRents τ (cityRadius N) + totalCommutingCosts τ (cityRadius N)) / N
      = 3 * costConstant τ * N ^ (1 / 2 : ℝ) / 2 := by
  rw [totalRents_cityRadius τ N (le_of_lt hN), totalCommutingCosts_cityRadius τ N (le_of_lt hN)]
  rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.rpow_add hN, Real.rpow_one]
  field_simp
  ring

/-- A firm's output in industry `j`: the Cobb–Douglas form `Ã k^β h^α (u n)^(1-α-β)`, in
productivity `Ã`, industry-specific physical capital `k`, human capital `h`, workers `n` and the
fraction `u` of their time at work, intended for positive inputs. Source: §2.2, p. 602. -/
noncomputable def output (A k h u n α β : ℝ) : ℝ :=
  A * k ^ β * h ^ α * (u * n) ^ (1 - α - β)

/-- The local external effect on productivity, `Ã = A H̃^γ Ñ^ε`, in the city's total human
capital `H̃` and total workers `Ñ`, both intended positive: the source's knowledge spillover,
taken as given by firms. Source: §2.2, p. 602. -/
noncomputable def productivity (A H N γ ε : ℝ) : ℝ := A * H ^ γ * N ^ ε

/-- The industry-specific productivity shock is first-order Markov, time-homogeneous, with
bounded support: its law is an initial distribution and one transition kernel, each giving
probability one to `[-M, M]`. Source: §2.2, p. 602. -/
structure IsBoundedMarkovShock (μ₀ : Measure ℝ) (κ : ProbabilityTheory.Kernel ℝ ℝ) (M : ℝ) :
    Prop where
  initial_isProbabilityMeasure : IsProbabilityMeasure μ₀
  isMarkovKernel : ProbabilityTheory.IsMarkovKernel κ
  initial_bounded : μ₀ (Set.Icc (-M) M) = 1
  step_bounded : ∀ x : ℝ, κ x (Set.Icc (-M) M) = 1

/-- Industry-specific physical capital accumulates log-linearly, `K' = K^ω X^(1-ω)`, from
investment `X` in that industry's good, both intended nonnegative. Source: §2.3, p. 604. -/
noncomputable def nextCapital (K X ω : ℝ) : ℝ := K ^ ω * X ^ (1 - ω)

/-- Human capital accumulates as `H' = H (B₀ + (1 - u) B₁)` with `B₀, B₁ ≥ 0`, the time not
spent working going to accumulate it. Source: §2.3, p. 604. -/
noncomputable def nextHumanCapital (H u B₀ B₁ : ℝ) : ℝ := H * (B₀ + (1 - u) * B₁)

/-- A household's period payoff, `N ∑ⱼ log (Cⱼ / N)`, for a household of `N > 0` members
consuming `C j > 0` of good `j`. Source: §2.3, p. 603. -/
noncomputable def periodUtility {J : Type*} [Fintype J] (N : ℝ) (C : J → ℝ) : ℝ :=
  N * ∑ j, Real.log (C j / N)

/-- The household's realised lifetime utility `(1 - δ) ∑ₜ δᵗ Nₜ ∑ⱼ log (C t j / Nₜ)` along one
path; the source's objective is its expectation `E₀`, which is not taken here. The sum is `0`
where the series does not converge. Source: §2.3, p. 603. -/
noncomputable def lifetimeUtility {J : Type*} [Fintype J] (δ : ℝ) (N : ℕ → ℝ)
    (C : ℕ → J → ℝ) : ℝ :=
  (1 - δ) * ∑' t : ℕ, δ ^ t * periodUtility (N t) (C t)

/-- The source's standing assumptions on time preference and population growth: members grow at
the exogenous rate `g_N` from `N₀ > 0`, and the discount factor satisfies `0 < δ < 1/(1 + g_N)`.
`-1 < g_N` is what makes that bound meaningful; the source states no sign for `g_N`.
Source: §2.3, p. 603. -/
structure IsAdmissibleHousehold (δ gN : ℝ) (N : ℕ → ℝ) : Prop where
  growth_gt : -1 < gN
  initial_pos : 0 < N 0
  growth : ∀ t : ℕ, N (t + 1) = (1 + gN) * N t
  discount_pos : 0 < δ
  discount_lt : δ < 1 / (1 + gN)

/-- The household's flow budget constraint (4): spending on consumption, investment and the
average commuting costs and rents of its members does not exceed its labour, capital and
transfer income. Source: §2.3, p. 604, equation (4). -/
def IsBudgetFeasible {J : Type*} [Fintype J] (p C X ACC AR N w u r K s H T : J → ℝ) : Prop :=
  ∑ j, p j * (C j + X j + (ACC j + AR j) * N j)
    ≤ ∑ j, (w j * N j * u j + r j * K j + s j * H j + p j * T j * N j)

/-- The property developer's objective, rents net of the subsidies paid to attract factors:
`b/2 (N/μ)^(3/2) - T N/μ - τᵏ r K/(p μ) - τʰ s H/(p μ)`, in a city that is one of `μ > 0`
identical cities of the industry. Source: §2.4, p. 605. -/
noncomputable def developerObjective (b N mu T tauK tauH r K s H p : ℝ) : ℝ :=
  b / 2 * (N / mu) ^ (3 / 2 : ℝ) - T * (N / mu) - tauK * (r * K / (p * mu))
    - tauH * (s * H / (p * mu))

/-- The constraint set of the developer's problem of §2.4, p. 605, for positive population `N`,
price `p` and stocks `K` and `H`: the two factor first-order conditions for physical and human
capital, the income a resident receives net of commuting costs, the participation constraint
that this income be at least the `Ibar` available in any other city of the industry, and the
zero profits that free entry forces. The number of cities `μ` in the industry is a positive
real, not an integer, since all cities of an industry are identical and the industry need not
split into whole cities.

This is the constraint set only: the maximisation of `developerObjective` over it is not stated
here. -/
structure IsDeveloperAllocation (Y N K H mu T tauK tauH r s p income Ibar alpha beta b : ℝ) :
    Prop where
  cities_pos : 0 < mu
  population_pos : 0 < N
  price_pos : 0 < p
  capital_pos : 0 < K
  humanCapital_pos : 0 < H
  participation : Ibar ≤ income
  capital_foc : (1 - tauK) * r / p = beta * Y / K
  humanCapital_foc : (1 - tauH) * s / p = alpha * Y / H
  resident_income : income
    = (1 - alpha - beta) * (Y / N) + T - 3 * b / 2 * (N / mu) ^ (1 / 2 : ℝ)
  zero_profit : T = b / 2 * (N / mu) ^ (1 / 2 : ℝ) - tauK * (r * K / (p * N))
    - tauH * (s * H / (p * N))

end Domains.Economics.Urban.UrbanGrowthModel
