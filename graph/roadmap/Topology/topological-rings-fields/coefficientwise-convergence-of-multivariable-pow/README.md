# Coefficientwise convergence of multivariable power series

Let $R$ be a semiring carrying a topology, and form the formal power series in any set of variables over $R$, with the product topology on their coefficients. A family of series converges to a given series along a filter if and only if, for every finitely supported monomial exponent, its coefficient converges along that filter to the corresponding coefficient of the given series.

## Idea

A basic neighbourhood can test only finitely many coefficients. Once each of these tests holds eventually, their intersection still holds eventually; there is no uniform test over all monomials.

## Statements

- [Convergence of formal series coefficient by coefficient (`MvPowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto`)](convergence-of-formal-series-coefficient-by-coef.md)

## In Mathlib

- [A basis of ideal conditions on coefficients when the coefficient ring is linearly topologized on both sides](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/LinearTopology.lean#L117 "MvPowerSeries.LinearTopology.hasBasis_nhds_zero")
- [The coefficientwise convergence criterion in one variable](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/PiTopology.lean#L98 "PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto")
