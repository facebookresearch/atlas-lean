# Monotone transition semigroups on a finite ordered set

Let $S$ be a finite nonempty partially ordered set with the $\sigma$-algebra of all its subsets, and let $Q$ be a [rate matrix](../rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md) on $S$ with the [transition function](ctmc-transition.md) $P(t)=e^{tQ}$. For $U\subseteq S$ write $Q(x,U)=\sum_{z\in U}Q(x,z)$. A function $f:S\to\mathbb R$ is increasing if $f(x)\le f(y)$ for $x\le y$, and an upper set is a set $U$ with $y\in U$ whenever $x\in U$ and $x\le y$.

1. The following are equivalent:

    - for every increasing $f$ and every $t\ge0$ the function $P(t)f$ is increasing;
    - $Q(x,U)\le Q(y,U)$ for all $x\le y$ and every upper set $U$ with $x\in U$ or $y\notin U$.

    In this case $Q$ is called *monotone*.
2. Let $Q$ be monotone. If $S$ has a least element $x_0$, then the law $P(t)(x_0,\cdot)$ increases with $t\ge0$ in the sense of [stochastic domination](../../../correlation-inequalities/first-order-stochastic-domination/first-order-stochastic-domination.md). If $S$ has a greatest element $x_1$, then the law $P(t)(x_1,\cdot)$ decreases with $t$.

## Depends on

- [Rate matrix](../rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Transition semigroup of a continuous-time Markov chain](ctmc-transition.md)
- [First-order stochastic domination](../../../correlation-inequalities/first-order-stochastic-domination/first-order-stochastic-domination.md)

## Proof depends on

- [Uniformization of the transition function](ctmc-transition-eq-exp-smul-uniformized.md)
- [Kolmogorov backward equation](has-deriv-at-ctmc-transition-backward.md) and [transition function at time zero is the identity](ctmc-transition-zero.md), for the derivative at $t=0$
- [Rate matrix annihilates the constant vector](../rate-matrices-of-finite-continuous-time-markov-c/mul-vec-one.md)
- [Chapman–Kolmogorov equation for the transition semigroup](ctmc-transition-add.md) and [transition function of a rate matrix is stochastic](ctmc-transition-mem-row-stochastic.md), for item 2

## Expansion

Compare the criterion with the cited articles, where the state spaces are more general.

## Sources

- W. A. Massey, *Stochastic orderings for Markov processes on partially ordered spaces*, Mathematics of Operations Research 12 (1987), 350–367, <https://doi.org/10.1287/moor.12.2.350>: background.
- T. Kamae, U. Krengel and G. L. O'Brien, *Stochastic inequalities on partially ordered spaces*, Annals of Probability 5 (1977), 899–912, <https://doi.org/10.1214/aop/1176995659>: background.

The statement in this form and its proof are derived here.
