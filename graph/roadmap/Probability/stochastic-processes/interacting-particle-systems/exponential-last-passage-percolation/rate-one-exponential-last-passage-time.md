# Rate-one exponential last-passage time

On a probability space let $(u(i,j))_{i,j\ge 1}$ be independent random variables with exponential law of rate one. For positive integers $M,N$, let $\Pi_{M,N}$ consist of the paths from $(1,1)$ to $(M,N)$ whose successive steps are $(1,0)$ or $(0,1)$. The exponential last-passage time is

$$
H(M,N)=\max_{\pi\in\Pi_{M,N}} \sum_{(i,j)\in\pi} u(i,j).
$$

The sum includes both endpoint sites, counted once each; at $M=N=1$ the path is just the one site. The same array gives the times for all positive pairs of sizes.

## Depends on

- [Integrals against the exponential law](../../../distributions/continuous/exponential-distribution/integral-exp-measure-eq-set-integral.md): the rate-one input law.
- [Independence of random variables](../../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md).
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md).
- [Exponential law](../../coalescence-and-consensus-limit-laws/exponential-law.md)

## Proof depends on

None.

## Sources

- K. Johansson, *Shape Fluctuations and Random Matrices*, Commun. Math. Phys. 209 (2000), 437–476, [DOI](https://doi.org/10.1007/s002200050027), §1, pp. 437–438 for $\Pi_{M,N}$ and Eq. (1.17), p. 441, for the rate-one model.
