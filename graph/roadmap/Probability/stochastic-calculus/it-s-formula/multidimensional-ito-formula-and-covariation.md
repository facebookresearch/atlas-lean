# Multidimensional Itô formula and covariation

Let $(\Omega,\mathcal F,(\mathcal F_t)_{t\ge0},\mathbb P)$ be a filtered probability space, $B=(B^1,\ldots,B^m)$ an $m$-dimensional $(\mathcal F_t)$-[Brownian motion](../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md), and $X=(X^1,\ldots,X^d)$ a $d$-dimensional Itô process

$$X^i_t=X^i_0+\int_0^tb^i_s\,ds+\sum_{k=1}^m\int_0^t\sigma^{ik}_s\,dB^k_s,\qquad i=1,\ldots,d,$$

with progressively measurable $b^i$ and $\sigma^{ik}$ satisfying $\int_0^t|b^i_s|\,ds<\infty$ and $\int_0^t(\sigma^{ik}_s)^2\,ds<\infty$ almost surely for every $t$. Then:

1. **Covariation.** For all $i,j$ and $t$, the sums $\sum_k(X^i_{t_{k+1}}-X^i_{t_k})(X^j_{t_{k+1}}-X^j_{t_k})$ over partitions of $[0,t]$ with mesh tending to $0$ converge in probability to

    $$[X^i,X^j]_t=\int_0^t(\sigma_s\sigma_s^{\mathsf T})_{ij}\,ds .$$

2. **Itô's formula.** For every $f\in C^2(\mathbb R^d)$, almost surely for all $t\ge0$,

    $$f(X_t)=f(X_0)+\sum_{i=1}^d\int_0^t\partial_if(X_s)\,dX^i_s+\frac12\sum_{i,j=1}^d\int_0^t\partial_{ij}f(X_s)\,d[X^i,X^j]_s,$$

    where $\int\partial_if(X)\,dX^i=\int\partial_if(X)b^i\,ds+\sum_k\int\partial_if(X)\sigma^{ik}\,dB^k$.

Example: if $X$ takes values in the simplex and $\sigma\sigma^{\mathsf T}(X_s)=\bigl(X^i_s(\delta_{ij}-X^j_s)\bigr)_{ij}$, as for the [K-allele Wright–Fisher diffusion](../../../Biology/population-genetics/diffusion-theory/wright-fisher-diffusion-with-selection-and-mutat/k-allele-wright-fisher-generator.md), then $d[X^i,X^j]_t=X^i_t(\delta_{ij}-X^j_t)\,dt$ and the second-order term of the formula is the diffusion part of that generator.

## Depends on

- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Multidimensional Brownian motion](../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Localized Itô integral and integrals up to stopping times](../it-integral/localized-ito-integral-and-integrals-up-to-stopp.md)
- [Itô processes and their quadratic variation](ito-processes-and-their-quadratic-variation.md)
- [Convergence in measure in the textbook ε-formulation](../../convergence-of-measures/convergence-in-probability/tendsto-in-measure-iff-tendsto-measure-a.md)
- [Quadratic covariation of semimartingales](semimartingales-with-jumps/quadratic-covariation-of-semimartingales.md)
- [The successive derivative criterion](../../../Analysis/calculus-in-normed-spaces/smooth-maps/higher-differentiability-in-normed-spaces/the-successive-derivative-criterion.md)

## Proof depends on

- [Products of progressive processes](../../stochastic-processes/filtrations/products-of-progressive-processes.md)
- [Itô's formula for Itô processes with locally integrable coefficients](ito-formula-for-ito-processes-time-dependent-loc.md)

## Expansion

- The Brownian coordinate covariations $[B^k,B^\ell]_t=\delta_{k\ell}t$.
- Convergence in probability of the mixed increment sums in item 1 for every sequence of partitions with vanishing mesh, with zero contribution from the drift terms.
- Progressive measurability and local square integrability of $\partial_i f(X)\sigma^{ik}$, and local integrability of $\partial_i f(X)b^i$ and $\partial_{ij}f(X)(\sigma\sigma^{\mathsf T})_{ij}$.
- The identity in item 2 for each $f\in C^2(\mathbb R^d)$ on a single event of probability one for all $t\ge0$.
- Agreement of the second-order term on the simplex with the diffusion part of the Wright–Fisher generator.

## Sources

- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts in Mathematics 113, Springer (1991), <https://link.springer.com/book/10.1007/978-1-4612-0949-2>, multidimensional Itô rule (statement and proof).
