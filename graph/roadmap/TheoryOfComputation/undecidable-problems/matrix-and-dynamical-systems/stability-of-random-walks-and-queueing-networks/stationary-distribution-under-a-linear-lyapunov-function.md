# Stationary distribution of a constrained random walk with a linear Lyapunov function

Let $(Q(t))_{t \ge 0}$ be the [Markov chain](constrained-homogeneous-random-walks.md) of a constrained homogeneous random walk in $\mathbb Z_+^d$, $d \ge 1$, that has a [linear Lyapunov function](linear-lyapunov-functions-for-constrained-walks.md) $w$ with constant $\gamma > 0$. Write $P_z$ and $E_z$ for the law and the expectation of the chain started at $z$, and

$$
\sigma = \inf\{t \ge 0 : Q(t) = 0\}, \qquad \tau = \inf\{t \ge 1 : Q(t) = 0\}.
$$

1. For every $z \in \mathbb Z_+^d$, $E_z[\sigma] \le w^{\mathsf T} z / \gamma$. In particular the walk reaches the origin from every state with probability $1$.
2. $E_0[\tau] \le 1 + \gamma^{-1} \sum_{i=1}^d w_i < \infty$.
3. The walk has exactly one stationary distribution $\pi$. For every state $z$

    $$
    \pi(z) = \frac{E_0\bigl[\#\{0 \le t < \tau : Q(t) = z\}\bigr]}{E_0[\tau]}, \qquad \pi(0) = \frac{1}{E_0[\tau]},
    $$

    and $\pi(z) = 0$ if $z$ cannot be reached from the origin.

## Depends on

- [Markov chain of a constrained walk](constrained-homogeneous-random-walks.md)
- [Linear Lyapunov functions for constrained random walks](linear-lyapunov-functions-for-constrained-walks.md)

## Proof depends on

- [Positive recurrence and stationary probability on a countable state space](../../../../Probability/markov-chains/foster-lyapunov-criteria/stationary-probability-and-positive-recurrence.md)
- [Drift comparison up to a stopping time](../../../../Probability/markov-chains/foster-lyapunov-criteria/drift-comparison-up-to-a-stopping-time.md)

## Expansion

A good expansion first compares the statement with Section 3 of Gamarnik's paper, which assumes separately that every state can reach the origin, then gives pages for the bound on the hitting time and for the representation of the stationary distribution by the excursions from one state.

## Sources

- D. Gamarnik, *On the Undecidability of Computing Stationary Distributions and Large Deviation Rates for Constrained Random Walks*, Mathematics of Operations Research 32(2) (2007), 257–265, <https://doi.org/10.1287/moor.1060.0247>, Section 3, in the numbering of arXiv:math/0204268v1 (not read; unverified), for the use of linear Lyapunov functions to certify positive recurrence.

The main result is derived here.
