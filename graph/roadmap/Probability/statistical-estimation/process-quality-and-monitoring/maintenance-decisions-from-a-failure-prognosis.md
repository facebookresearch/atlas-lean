# Maintenance decisions from a failure prognosis

This node records an open direction: how a degradation prognosis should inform maintenance decisions, through the utility of a
maintenance policy and the predictive risk of the prognosis, beyond identifiability of the degradation model.

One proposed formulation is the following. For a fixed threshold $b>0$ and a positive random rate $R$, take the
failure time without maintenance to be $T=b/R$. Fix an inspection time $s$ and a horizon $h$ with $0<s<h$.
Assume a joint law of $R$ and a real measurement error $\varepsilon$ under which $T>s$ and the reading
$X=Rs+\varepsilon$ is positive almost surely. Let $Z$ be the projected log failure time from this reading at $s$.
The policy must be a measurable function of $Z$ alone.

Write $Y=1$ if $T\le h$ and $Y=0$ otherwise. For costs $0<c<C$, servicing now costs $c$ and waiting costs $CY$.
Take utility to be minus expected cost. For a measurable forecast $q(Z)\in[0,1]$ of failure by $h$, take predictive
risk to be $E[(q(Z)-Y)^2]$.

**Decision target.** Let $p(Z)$ be a version of $E[Y\mid\sigma(Z)]$. Show that, almost surely given the observed
prognosis $Z$, servicing is the unique action minimizing conditional expected cost if $Cp(Z)>c$ and waiting is
the unique minimizing action if $Cp(Z)<c$. At equality both actions minimize conditional expected cost.
Either measurable choice on the tie set is allowed.

## Depends on

- [Linear damage path in each scenario](../../nonparametric-survival/reliability-and-monitoring/failure-probability-given-a-sensor-reading/linear-damage.md)
- [Sensor reading of a damage value with nonzero gain](../../nonparametric-survival/reliability-and-monitoring/failure-probability-given-a-sensor-reading/sensor-reading.md), with unit gain and zero offset.
- [Projected log failure time from one reading](projected-log-failure-time-from-one-reading.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Conditional expectation given a σ-field](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [For a nonnegative rate, failure by time t is exactly D ≤ d0 + r t](../../nonparametric-survival/reliability-and-monitoring/failure-probability-given-a-sensor-reading/damage-lifetime-linear-damage-le-iff.md)
- [Measurable Bayes actions over a finite action space](../../bayesian-statistics/decision-theory/measurable-bayes-actions-over-a-finite-action-sp/has-argmin-estimator-of-finite.md)
- [Bayes risk over a finite action space](../../bayesian-statistics/decision-theory/measurable-bayes-actions-over-a-finite-action-sp/bayes-risk-eq-lintegral-i-inf-of-finite.md)

## Expansion

A good expansion states a precise decision-theoretic result for maintenance under a degradation model from a checked source, with
its loss and information structure, and links the identifiability page.

Specify the observation law for the projected log time and the comparison of predictive risk with policy utility.

## Related results

- [Identifiability of a linear degradation path](../identifiability-from-partial-observations/identifiability-and-gauge-freedom/identifiability-of-a-linear-degradation-path.md): identification from the law of two noisy readings is a different question from choosing an action after one reading.
- [Lognormal rate of linear degradation](lognormal-rate-of-linear-degradation.md): a distributional model for the rate before observing the unit.

## Sources

- NIST/SEMATECH, [*e-Handbook of Statistical Methods*, §8.4.2.3](https://www.itl.nist.gov/div898/handbook/apr/section4/apr423.htm), National Institute of Standards and Technology, linear drift to a critical value and the projection from a single reading (HTTP Last-Modified 2025-09-11; accessed 2026-12-20). The decision target is proposed here, not attributed to the handbook.
