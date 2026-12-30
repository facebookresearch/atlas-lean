# Large deviation rates of constrained random walks are undecidable

There is no algorithm that decides, given a [constrained homogeneous random walk](constrained-homogeneous-random-walks-in-the-orthant.md) in $\mathbb Z_+^d$, a [linear Lyapunov function](linear-lyapunov-functions-for-constrained-walks.md) for it with nonnegative integer entries and an index $i \in \{1, \dots, d\}$, whether the [lower large deviation rate](large-deviation-rates-of-a-constrained-walk.md) $L_-(e_i)$ in the direction of the $i$-th unit vector is at most $1$; the same holds for the upper rate $L_+(e_i)$. This remains so for inputs for which $L_-(e_i) = L_+(e_i)$ is known to be either $\log 2$ or $+\infty$.

Consequently (Gamarnik) neither $L_-(v) \le r$ nor $L_+(v) \le r$ is decidable for a given walk, linear Lyapunov function, vector $v$ with nonnegative integer entries and rational number $0 \le r \le 1$. Moreover no algorithm computes the rates approximately: none decides whether a rate that is $\log 2$ or $+\infty$ is finite.

## Depends on

- [Constrained homogeneous random walks in the orthant](constrained-homogeneous-random-walks-in-the-orthant.md)
- [Linear Lyapunov functions for constrained random walks](linear-lyapunov-functions-for-constrained-walks.md)
- [Large deviation rates of a constrained random walk](large-deviation-rates-of-a-constrained-walk.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Constrained random walk of a two-counter machine](constrained-walk-of-a-two-counter-machine.md)
- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Expansion

A good expansion first compares the statement with Theorem 3 of Gamarnik's paper and with its sign convention for the rates. The remaining step is the passage from the counter machines of [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md) to the machines used by the walk.

## Sources

- D. Gamarnik, *On the Undecidability of Computing Stationary Distributions and Large Deviation Rates for Constrained Random Walks*, Mathematics of Operations Research 32(2) (2007), 257–265, <https://doi.org/10.1287/moor.1060.0247>, Section 6, Theorem 3, in the numbering of arXiv:math/0204268v1 (not read; unverified), for the statement with $v$ and $r$ in the input.

The statement with unit vectors and the fixed bound $1$ is derived here.
