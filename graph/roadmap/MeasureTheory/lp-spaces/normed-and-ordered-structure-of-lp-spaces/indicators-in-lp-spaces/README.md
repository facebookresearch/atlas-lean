# Indicators in Lp spaces

For a measure $μ$ and a set $S$ measurable up to a $μ$-null set, the $L^p(μ)$ seminorm of the function equal to $f$ on $S$ and zero elsewhere equals the $L^p$ seminorm of $f$ for the restricted measure $μ$ on $S$. Here $f$ takes values in an additive monoid with a topology and a continuous extended seminorm, and $p$ is an extended nonnegative exponent.

## Idea

One description removes values of the function; the other removes mass from the measure. Both leave exactly the same contribution on the retained set.

## Statements

- [Restricting the measure computes an indicator seminorm](restricting-the-measure-computes-an-indicator-se.md) — `MeasureTheory.eLpNorm_indicator_eq_eLpNorm_restrict`.
- [$L^p$ membership under truncation to a set](lp-membership-under-truncation-to-a-set.md): membership after setting the function to zero outside the set.

## In Mathlib

- [`MeasureTheory.indicatorConstLp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/LpSpace/Indicator.lean#L107 "MeasureTheory.indicatorConstLp"): a constant on a measurable set of finite mass as an Lp element.
