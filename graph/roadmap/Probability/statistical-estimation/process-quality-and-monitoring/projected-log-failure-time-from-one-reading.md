# Projected log failure time from one reading

The NIST/SEMATECH *e-Handbook of Statistical Methods*, §8.4.2.3 (page last modified 2025-09-11), states the following claim.

A unit starts at zero damage. Its damage at time $u \ge 0$ is $Ru$ for a constant rate $R > 0$.
Failure occurs when the damage first reaches a fixed level $b > 0$. Use numerical values in fixed units.

Given one positive damage reading $d$ at time $t > 0$, fit a line through the origin with slope $d/t$.
Let $\widehat T$ be the time when this line reaches $b$. Its projected log failure time satisfies

$$\log \widehat T=\log\!\left(\frac{b}{d/t}\right)=\log b-(\log d-\log t).$$

## Depends on

- [Linear damage path in each scenario](../../nonparametric-survival/reliability-and-monitoring/failure-probability-given-a-sensor-reading/linear-damage.md), with initial damage zero.
- [Lifetime (D − d0) / r of a positive-rate linear path started below D](../../nonparametric-survival/reliability-and-monitoring/failure-probability-given-a-sensor-reading/damage-lifetime-linear-damage.md), applied to the fitted rate.
- [Real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- [The logarithm of a ratio is a difference of logarithms](../../../Physics/quantities-and-measurement/quantity-calculus-and-dimensionless-groups/log-ratio-eq-log-sub-log.md), applied to the dimensionless numerical values.

## Expansion

Record a fixed-version source for this single-reading projection. Separate the crossing time of the fitted line from the true lifetime when the reading has measurement error.

## Sources

- NIST/SEMATECH, [*e-Handbook of Statistical Methods*, §8.4.2.3](https://www.itl.nist.gov/div898/handbook/apr/section4/apr423.htm), National Institute of Standards and Technology, regression method for a common failure level and zero initial damage, the rate estimate and the display for $y_{ijk}$ (HTTP Last-Modified 2025-09-11; accessed 2026-12-20).
