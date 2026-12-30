# Constrained random walk of a two-counter machine

A *two-counter machine* has states $1, \dots, m$ with $m \ge 2$, the initial state $1$, the halting state $m$, and two counters with values in $\{0, 1, 2, \dots\}$. In a state $s \ne m$ its next state and the change of each counter by $-1$, $0$ or $1$ are determined by $s$ and by which of the two counters are zero; a counter that is zero is not decreased. It starts in state $1$ with both counters zero. Let $T \in \{1, 2, \dots\} \cup \{\infty\}$ be the number of steps after which it reaches state $m$, with $T = \infty$ if it never does.

There is an algorithm that, given a two-counter machine with $m$ states, constructs a [constrained homogeneous random walk](constrained-homogeneous-random-walks-in-the-orthant.md) in dimension $d = m + 5$, all of whose transition probabilities are $0$, $1/2$ or $1$, a [linear Lyapunov function](linear-lyapunov-functions-for-constrained-walks.md) $w$ for it with entries in $\{1, 6\}$, and an index $i \in \{1, \dots, d\}$, such that the [stationary distribution](stationary-distribution-under-a-linear-lyapunov-function.md) $\pi$ of the walk satisfies, with the $i$-th unit vector $e_i$ and $2^{-\infty} = 0$,

$$
\pi(0) = \frac{1}{6 - 3 \cdot 2^{-T}}, \qquad
\pi(n e_i) = \begin{cases} 2^{-n}\, \pi(0) & \text{if } 1 \le n \le T, \\ 0 & \text{if } n > T. \end{cases}
$$

So $\pi(0) = 1/6$ if the machine does not halt and $\pi(0) > 1/6$ if it halts.

## Depends on

- [Constrained homogeneous random walks in the orthant](constrained-homogeneous-random-walks-in-the-orthant.md)
- [Linear Lyapunov functions for constrained random walks](linear-lyapunov-functions-for-constrained-walks.md)
- [Stationary distribution of a constrained random walk with a linear Lyapunov function](stationary-distribution-under-a-linear-lyapunov-function.md)

## Proof depends on

- [Stationary distribution of a constrained random walk with a linear Lyapunov function](stationary-distribution-under-a-linear-lyapunov-function.md)

## Expansion

A good expansion first compares the construction with the one in Section 5 of Gamarnik's paper, then gives pages for:

- the walk itself: one coordinate for each state of the machine, the two counters, two step counts and a switch that is turned off by a fair coin or by the halting state, after which all coordinates but one decrease to zero and then the last one;
- the check of the linear Lyapunov inequality on every face;
- the length of an excursion from the origin and the visits to the points $n e_i$, as functions of the number of successful coin tosses and of $T$.

## Sources

- D. Gamarnik, *On the Undecidability of Computing Stationary Distributions and Large Deviation Rates for Constrained Random Walks*, Mathematics of Operations Research 32(2) (2007), 257–265, <https://doi.org/10.1287/moor.1060.0247>, Section 5, Theorem 2 and Proposition 1, in the numbering of arXiv:math/0204268v1 (not read; unverified), for the simulation of counter machines by constrained random walks interleaved with a Bernoulli process.

The main result, with a different walk, is derived here.
