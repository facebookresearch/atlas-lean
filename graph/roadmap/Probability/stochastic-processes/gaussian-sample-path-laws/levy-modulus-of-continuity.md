# Levy's modulus of continuity of Brownian motion

The largest absolute increment of Brownian motion over the intervals of length $h$ in $[0,1]$, divided by $\sqrt{2h\log(1/h)}$, almost surely has limit superior one as $h\downarrow0$: this is Lévy's modulus of continuity. The increment at a fixed starting time is much smaller; divided by the same quantity it tends to zero in probability.

**Theorem (Lévy's modulus of continuity).** Let $(B_t)_{t\ge0}$ be a standard linear Brownian motion. Then almost surely

$$\limsup_{h\downarrow0}\ \sup_{0\le t\le1-h}\frac{|B_{t+h}-B_t|}{\sqrt{2h\log(1/h)}}=1 .$$

## Expansion

For the upper bound, discretize time along dyadic grids, bound the maximal increment over each grid by the Gaussian tail and a union bound, and interpolate between grid points with Holder continuity; apply the first Borel-Cantelli lemma along the dyadic scales. For the lower bound, fix delta > 0 and, for each n, use independence of the 2^n increments within the grid of mesh h = 2^{-n} and the Gaussian tail lower bound to show that the probability that no increment exceeds (1 - delta) sqrt(2 h log(1/h)) is at most exp(-c 2^{n delta}) for some c > 0 and all large n, which is summable in n; apply the first Borel-Cantelli lemma again, so no independence across scales is needed.

## Depends on

- [Existence of Brownian motion](../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)

## Proof depends on

- [Hölder continuity of Brownian paths](../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/ae-holder-on-with.md)
- [Two-sided Gaussian tail](../../high-dimensional-probability/generic-chaining-and-gaussian-processes/gaussian-real-abs-tail.md)
- [First Borel–Cantelli lemma for outer measures](../../foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)

## Sources

- P. Morters and Y. Peres, Brownian Motion, Cambridge University Press (2010), Chapter 1, Theorem 1.14, <https://doi.org/10.1017/CBO9780511750489>.
