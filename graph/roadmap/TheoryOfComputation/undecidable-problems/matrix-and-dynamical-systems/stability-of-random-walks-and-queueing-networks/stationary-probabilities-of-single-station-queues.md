# Stationary probabilities and large deviation rates of single-station queueing systems

A *single-station queueing system* has $I$ part types; a part of type $i$ visits the station $J_i$ times, with unit service time at each visit, and at each multiple of a fixed integer $M$ one part of type $i$ arrives with probability $p_i$, independently for all multiples and all types. A *generalized priority policy* selects the buffer to be served as a fixed function of the set of nonempty buffers.

**Theorem (Gamarnik).** There is no algorithm that decides, given a single-station queueing system with rational data, a generalized priority policy, a linear Lyapunov function for the resulting Markov chain and a rational number $0 \le r \le 1$, whether the stationary probability of the empty system is at most $r$, and there is none that decides, given also a direction $v$, whether the large deviation rate of the stationary distribution in the direction $v$ is at most $r$.

## Depends on

- [Linear Lyapunov functions for constrained random walks](linear-lyapunov-functions-for-constrained-walks.md)
- [Large deviation rates of a constrained random walk](large-deviation-rates-of-a-constrained-walk.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Comparing a stationary probability of a constrained random walk with a rational number is undecidable](comparing-a-stationary-probability-is-undecidable.md)
- [Large deviation rates of constrained random walks are undecidable](large-deviation-rates-of-constrained-walks-are-undecidable.md)

## Expansion

A good expansion first compares the statement with Theorem 4 of Gamarnik's paper: the state space of the queueing system, the definition of a linear Lyapunov function for it, and the assumptions on reachability. It then gives a page for the queueing model as a Markov chain and a page for the simulation of a constrained random walk or of a counter machine by such a system.

## Sources

- D. Gamarnik, *On the Undecidability of Computing Stationary Distributions and Large Deviation Rates for Constrained Random Walks*, Mathematics of Operations Research 32(2) (2007), 257–265, <https://doi.org/10.1287/moor.1060.0247>, Section 7, Theorem 4, in the numbering of arXiv:math/0204268v1 (not read; unverified).
