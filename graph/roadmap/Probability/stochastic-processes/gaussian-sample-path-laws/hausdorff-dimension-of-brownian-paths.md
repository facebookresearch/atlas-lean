# Hausdorff dimension of Brownian paths and graphs

The range of Brownian motion in dimension at least two has Hausdorff dimension two, and the graph of linear Brownian motion has dimension three halves.

**Theorem (Hausdorff dimension of Brownian paths).** Let $\dim_H$ denote Hausdorff dimension. If $B$ is a standard Brownian motion in $\mathbb R^d$ with $d\ge2$, then almost surely $\dim_H B([0,1])=2$. If $B$ is a standard linear Brownian motion, then almost surely the graph $\{(t,B_t):t\in[0,1]\}\subset\mathbb R^2$ has Hausdorff dimension $3/2$ and the zero set $\{t\in[0,1]:B_t=0\}$ has Hausdorff dimension $1/2$.

## Expansion

Obtain the upper bounds from Holder continuity of every order below one half and the behaviour of Hausdorff dimension under Holder maps, using the natural coverings by images of short time intervals. Prove the lower bounds with the energy method: show that the occupation measure has finite alpha-energy for every alpha below the claimed dimension and apply the mass distribution principle (Frostman). For the zero set use the inverse local time, a stable subordinator of index one half.

## Depends on

- [Multidimensional Brownian motion](../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Hausdorff dimension function](../../../MeasureTheory/geometric-measure-theory/dimension-functions-for-hausdorff-measures/hausdorff-dimension-function.md)

## Proof depends on

- [Hölder continuity of Brownian paths](../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/ae-holder-on-with.md)
- [Inverse Brownian local time as a $1/2$-stable subordinator](../../stochastic-calculus/one-dimensional-diffusions/brownian-local-time-and-excursions/inverse-local-time-as-half-stable-subordinator.md)

## Sources

- P. Morters and Y. Peres, Brownian Motion, Cambridge University Press (2010), Chapter 4, <https://doi.org/10.1017/CBO9780511750489>.
