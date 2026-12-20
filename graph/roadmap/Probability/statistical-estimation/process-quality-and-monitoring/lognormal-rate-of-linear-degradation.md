# Lognormal rate of linear degradation

The NIST/SEMATECH *e-Handbook of Statistical Methods*, §8.4.2.3 (page last modified 2025-09-11), states the following claim.

At a fixed stress, let $R$ be a positive real random variable on a probability space. A unit accumulates damage
$Rt$ at time $t \ge 0$ and fails at the fixed level $b > 0$. Its failure time is $T=b/R$. Use numerical values
in fixed units.

If $T$ has a lognormal distribution, then $R$ has a lognormal distribution.

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Linear damage path in each scenario](../../nonparametric-survival/reliability-and-monitoring/failure-probability-given-a-sensor-reading/linear-damage.md), with initial damage zero.
- [Lifetime (D − d0) / r of a positive-rate linear path started below D](../../nonparametric-survival/reliability-and-monitoring/failure-probability-given-a-sensor-reading/damage-lifetime-linear-damage.md)
- [Log-normal distribution](../../distributions/continuous/gaussian-and-log-normal-laws/log-normal-distribution/log-normal-measure.md)

## Proof depends on

- [Real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md), as the inverse of the exponential on positive values.
- [The logarithm of a ratio is a difference of logarithms](../../../Physics/quantities-and-measurement/quantity-calculus-and-dimensionless-groups/log-ratio-eq-log-sub-log.md), applied to the dimensionless numerical values.
- [Reflection of a real Gaussian law](../../distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/reflection-of-a-real-gaussian-law.md)

## Expansion

Record a fixed-version source for this implication and specify the passage between a lognormal law and the Gaussian law of its logarithm. Keep the failure level fixed.

## Sources

- NIST/SEMATECH, [*e-Handbook of Statistical Methods*, §8.4.2.3](https://www.itl.nist.gov/div898/handbook/apr/section4/apr423.htm), National Institute of Standards and Technology, regression method for zero initial damage, the paragraph on the random rate after the residual variance estimate. The failure level here is constant (HTTP Last-Modified 2025-09-11; accessed 2026-12-20).
