# Stationary residual-workload law under single-class count balance

For a single class with state-dependent arrivals and equal sharing of service, adjacent-count balance gives a stationary law for the population and residual workloads. The stationary count distribution uses the workload law only through its mean.

Let arrivals be driven by a Poisson clock with rate $\alpha(n)\ge 0$ at current population $n\ge 0$. Each arrival brings an independent workload with common law $\nu$ on $[0,\infty)$ and mean $1$, independent of the randomness driving the arrival clock. Let $\beta(0)=0$ and $\beta(n)>0$ for $n\ge1$. With $n>0$ customers present, each residual workload decreases at rate $\beta(n)/n$; a customer departs when its residual workload reaches zero. The state records the count and the unordered collection of residual workloads, including multiplicities.

Let $\overline\nu$ be the [equilibrium residual measure](../equilibrium-residual-service-measures/equilibrium-residual-measure.md) of $\nu$, with tail $\overline\nu((x,\infty))=\int_x^\infty \nu((y,\infty))\,dy$ for $x\ge0$. Suppose the probability mass function $\pi$ on the nonnegative integers satisfies

$$
\pi(n+1)\beta(n+1)=\pi(n)\alpha(n)\quad(n\ge0),\qquad
\sum_{n\ge0}\pi(n)\alpha(n)<\infty.
$$

Then the residual-workload process has a stationary law that gives count $n$ probability $\pi(n)$ and, conditional on any count $n$ of positive probability, gives the unordered workloads the law of $n$ independent draws from $\overline\nu$. At $n=0$ the collection is empty. In particular the stationary count law is the same for every workload law of mean $1$ under the same $\alpha$ and $\beta$.

## Depends on

- [Poisson process](../../point-processes/poisson-processes/is-poisson-process.md)
- [Independence of σ-fields, random variables and events](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Equilibrium residual measure](../equilibrium-residual-service-measures/equilibrium-residual-measure.md)

## Proof depends on

- [Density of the equilibrium residual measure](../equilibrium-residual-service-measures/equilibrium-residual-measure-eq-with-den.md)
- [Mass of the equilibrium residual measure](../equilibrium-residual-service-measures/equilibrium-residual-measure-univ.md)
- [Joint law of a finite independent family of random variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md)

## Expansion

State the stationary residual-workload law for a renewal process with independent workload draws. State the invariant law for the auxiliary process that fixes the population by renewing completed workloads, the uniform small-time transition-kernel comparison under adjacent-count balance, and its passage to stationarity. Keep the treatment of a workload atom at zero separate from the positive-workload comparison.

## Sources

- S. Zachary, [“A note on insensitivity in stochastic networks”](https://resolve-he.cambridge.org/core/services/aop-cambridge-core/content/view/42938DEFFEAB46B4480941B5CED4B19E/S0021900200002837a.pdf/note_on_insensitivity_in_stochastic_networks.pdf), *Journal of Applied Probability* 44 (2007), 238–248, [DOI](https://doi.org/10.1239/jap/1175267175), §2, pp. 239–240 for the model, normalization and residual law; Theorem 1, Eqs. (1)–(2), p. 241; proof pp. 241–243, including the zero-workload convention and Eqs. (4)–(8).
