# Lévy's third arcsine law for positive occupation time

The fraction of time $\Gamma_t^+ / t$ that a standard one-dimensional Brownian motion spends strictly above zero during $[0, t]$ follows the standard arcsine distribution on $[0, 1]$.

Let $(B_s)_{s \ge 0}$ be a standard real Brownian motion with continuous sample paths and $B_0 = 0$. For $t > 0$, define the positive occupation time

$$
\Gamma_t^+ = \int_0^t \mathbf{1}_{\{B_s > 0\}}\,ds.
$$

Then $\Gamma_t^+ / t$ has the standard arcsine distribution on $[0, 1]$: for every $u \in [0, 1]$,

$$
\mathbb{P}(\Gamma_t^+ \le u t) = \frac{2}{\pi} \arcsin(\sqrt{u}).
$$

The law is concentrated near $0$ and $1$ rather than $1/2$: a typical Brownian path spends most of $[0, t]$ on one side of the origin. It arises both as the Donsker scaling limit of the discrete arcsine law for $N_n^+ / n$ and by Laplace inversion of Kac's occupation-time resolvent.

## Depends on

- [Arcsine distribution on the unit interval](arcsine-distribution.md)
- [Existence of Brownian motion](../../../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)

## Proof depends on

- [Arcsine distribution on the unit interval](arcsine-distribution.md)
- [Cumulative distribution function of the arcsine law](../cdf-arcsine-measure.md)
- [Discrete arcsine laws for continuous symmetric random walks](../fluctuation-theory-and-sparre-andersen/discrete-arcsine-law-for-symmetric-walks.md)
- [Donsker's invariance principle](../../../../central-limit-theorems/donsker-s-invariance-principle/donsker-invariance-principle.md)

## Sources

- P. Lévy, *Sur certains processus stochastiques homogènes*, Compositio Math. 7 (1940), 283–339, [NUMDAM](https://www.numdam.org/item/CM_1940__7__283_0/).
- P. Mörters and Y. Peres, *Brownian Motion*, Cambridge University Press (2010), Chapter 5, [Cambridge University Press](https://doi.org/10.1017/CBO9780511750489).
- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Springer (1991), Chapter 4, Section 4.4, [Springer](https://doi.org/10.1007/978-1-4612-0949-2).
