# Stationary probabilities of constrained random walks can be approximated

There is an algorithm that, given a [constrained homogeneous random walk](constrained-homogeneous-random-walks-in-the-orthant.md) in $\mathbb Z_+^d$, a [linear Lyapunov function](linear-lyapunov-functions-for-constrained-walks.md) for it with nonnegative integer entries, a state $z \in \mathbb Z_+^d$ and a rational number $\varepsilon > 0$, computes a rational number $\rho$ with $|\rho - \pi(z)| \le \varepsilon$, where $\pi$ is the [stationary distribution](stationary-distribution-under-a-linear-lyapunov-function.md) of the walk.

So each stationary probability is a computable real number, uniformly in the walk, although [its comparison with a rational number is undecidable](comparing-a-stationary-probability-is-undecidable.md).

## Depends on

- [Constrained homogeneous random walks in the orthant](constrained-homogeneous-random-walks-in-the-orthant.md)
- [Linear Lyapunov functions for constrained random walks](linear-lyapunov-functions-for-constrained-walks.md)
- [Stationary distribution of a constrained random walk with a linear Lyapunov function](stationary-distribution-under-a-linear-lyapunov-function.md)

## Proof depends on

- [Stationary distribution of a constrained random walk with a linear Lyapunov function](stationary-distribution-under-a-linear-lyapunov-function.md)

## Expansion

A good expansion first compares the statement with Theorem 6 of Gamarnik's paper, which rests on the mixing bounds of Meyn and Tweedie for geometric Lyapunov functions, then gives a page for the exponential bound on the length of an excursion from the origin, with constants computed from the walk and its linear Lyapunov function.

## Sources

- D. Gamarnik, *On the Undecidability of Computing Stationary Distributions and Large Deviation Rates for Constrained Random Walks*, Mathematics of Operations Research 32(2) (2007), 257–265, <https://doi.org/10.1287/moor.1060.0247>, Section 8, Theorem 6, in the numbering of arXiv:math/0204268v1 (not read; unverified), for the approximate computation of stationary probabilities from a geometric Lyapunov function.

The statement for linear Lyapunov functions is derived here.
