# Geometric ergodicity in total variation

Let $P$ be a Markov transition kernel on a measurable space $(\mathcal X,\mathcal A)$ with stationary probability measure $\pi$, and let $P^n(x,\cdot)$ denote the $n$-step transition law from $x\in\mathcal X$. For probability measures $\mu$ and $\nu$ on this space, write $\|\mu-\nu\|_{\mathrm{TV}}=\sup_{A\in\mathcal A}|\mu(A)-\nu(A)|$.

**Definition.** The kernel is geometrically ergodic with respect to $\pi$ if there are a number $0<\rho<1$ and a measurable function $M:\mathcal X\to[0,\infty]$, finite $\pi$-almost everywhere, such that

$$
\|P^n(x,\cdot)-\pi\|_{\mathrm{TV}}\le M(x)\rho^n
$$

for every integer $n\ge 1$ and $\pi$-almost every $x$. The rate $\rho$ is common to all these starting states. Since the time index is countable, the bounds hold simultaneously for all $n\ge 1$ on a single set of full $\pi$-measure.

## Depends on

- [Total variation distance between finite measures](../convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md), in the supremum-over-events convention for probability measures.

## Sources

- G. O. Roberts and J. S. Rosenthal, *General state space Markov chains and MCMC algorithms*, Probability Surveys 1 (2004), 20–71, <https://arxiv.org/pdf/math/0404033v4>: §3.4, p. 37, definition of geometric ergodicity.
