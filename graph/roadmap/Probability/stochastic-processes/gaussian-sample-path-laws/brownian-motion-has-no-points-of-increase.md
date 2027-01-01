# Dvoretzky-Erdos-Kakutani: Brownian motion has no points of increase

Although Brownian paths have dense local maxima, almost surely there is no time at which a Brownian path is locally increasing.

**Theorem (Dvoretzky–Erdős–Kakutani).** Let $(B_t)_{t\ge0}$ be a standard linear Brownian motion. A time $t>0$ is a point of increase of a function $f$ if there is $\delta>0$ with $f(s)\le f(t)\le f(u)$ for all $s\in(t-\delta,t)$ and $u\in(t,t+\delta)$. Then almost surely $B$ has no point of increase.

## Expansion

Reduce to showing that for fixed rational endpoints the probability that some time is a point of increase within an interval is zero. Bound this probability through the event that a random walk approximation stays above its value on one side and below on the other, which has probability of order 1/log n by fluctuation estimates. Peres's argument uses the random walk analogue and a second-moment comparison to show that the expected number of approximate points of increase stays bounded while their probability tends to zero.

## Depends on

- [Existence of Brownian motion](../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)

## Proof depends on

- [Strong Markov property of Brownian motion](../../stochastic-calculus/markov-properties-and-paths-of-brownian-motion/strong-markov-property-and-reflection-principle/strong-markov.md)
- [Reflection principle](../../stochastic-calculus/markov-properties-and-paths-of-brownian-motion/strong-markov-property-and-reflection-principle/reflection-principle.md)

## Sources

- Y. Peres, Points of increase for random walks, Israel Journal of Mathematics 95 (1996), 341-347, <https://doi.org/10.1007/BF02761045>.
- P. Morters and Y. Peres, Brownian Motion, Cambridge University Press (2010), Chapter 5, Section 5.2, <https://doi.org/10.1017/CBO9780511750489>.
