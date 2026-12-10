# Posterior predictive tail area

Given an observed dataset and a real-valued statistic, the upper posterior predictive tail area is the probability that a replicate of the same experiment has a statistic at least as large as the observed one.

Let $y$ be the observations, and let $Q_y$ be their model's [posterior predictive distribution](posterior-predictive-distribution.md) for a replicate $Y^{\mathrm{rep}}$ on the same data space, with the design held fixed. For a measurable statistic $T$ on this space, define

$$
p_T(y)=Q_y\bigl(\{z:T(z)\ge T(y)\}\bigr).
$$

Use a specified version of $Q_y$ at the observation; in a discrete model it is enough that $y$ have positive marginal probability. The inequality includes ties.

## Reading the comparison

Choose $T$ to measure a feature the model is supposed to reproduce. For example, in an ordered binary sequence, count changes between adjacent trials. In each replicate, draw the parameter once from the posterior, generate a sequence of the observed length conditional on that draw, and count its changes. The fraction of replicates that reach or exceed the observed count estimates the tail area. A small value says that the fitted model rarely reproduces **that much of that feature**; it is not the probability that the model is false. A statistic that discards order cannot expose a failure to reproduce order among sequences with the same count.

## Depends on

- [The posterior predictive distribution](posterior-predictive-distribution.md)
- [Measurable function](../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)

## Proof depends on

None. This is a definition.

## Sources

- A. Gelman et al., *Bayesian Data Analysis*, 3rd ed., [§6.3, “Notation for replications” and “Test quantities,” pp. 145–146](https://users.aalto.fi/~ave/BDA3.pdf#page=155). This is the data-only statistic case; the book also allows a discrepancy depending on the parameter.
- *Stan User's Guide*, [“Posterior ‘p-values’”](https://mc-stan.org/docs/stan-users-guide/posterior-predictive-checks.html#posterior-p-values), for estimating a tail area with replicated statistics.
