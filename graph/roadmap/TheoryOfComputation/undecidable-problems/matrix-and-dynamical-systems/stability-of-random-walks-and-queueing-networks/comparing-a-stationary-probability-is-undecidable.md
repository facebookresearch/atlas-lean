# Comparing a stationary probability of a constrained random walk with a rational number is undecidable

There is no algorithm that decides, given a [constrained homogeneous random walk](constrained-homogeneous-random-walks-in-the-orthant.md) and a [linear Lyapunov function](linear-lyapunov-functions-for-constrained-walks.md) $w$ for it with nonnegative integer entries, whether its [stationary distribution](stationary-distribution-under-a-linear-lyapunov-function.md) $\pi$ satisfies $\pi(0) \le 1/6$. This holds even for walks whose transition probabilities all lie in $\{0, 1/2, 1\}$.

Consequently (Gamarnik) there is no algorithm that decides, given such a walk, such a $w$ and a rational number $0 \le r \le 1$, whether $\pi(0) \le r$.

## Depends on

- [Constrained homogeneous random walks in the orthant](constrained-homogeneous-random-walks-in-the-orthant.md)
- [Linear Lyapunov functions for constrained random walks](linear-lyapunov-functions-for-constrained-walks.md)
- [Stationary distribution of a constrained random walk with a linear Lyapunov function](stationary-distribution-under-a-linear-lyapunov-function.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Constrained random walk of a two-counter machine](constrained-walk-of-a-two-counter-machine.md)
- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Expansion

A good expansion first compares the statement with Theorem 2 of Gamarnik's paper. The remaining step is the passage from the counter machines of [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md), which change or test one counter at a time, to the machines used by the walk.

## Sources

- D. Gamarnik, *On the Undecidability of Computing Stationary Distributions and Large Deviation Rates for Constrained Random Walks*, Mathematics of Operations Research 32(2) (2007), 257–265, <https://doi.org/10.1287/moor.1060.0247>, Section 5, Theorem 2, in the numbering of arXiv:math/0204268v1 (not read; unverified), for the statement with $r$ in the input.

The statement with the fixed number $1/6$ is derived here.
