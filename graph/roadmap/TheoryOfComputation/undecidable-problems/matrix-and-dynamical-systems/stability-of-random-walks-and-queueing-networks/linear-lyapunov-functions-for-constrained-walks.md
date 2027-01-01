# Linear Lyapunov functions for constrained random walks

Let $d \ge 1$. A *linear Lyapunov function* for a [constrained homogeneous random walk](constrained-homogeneous-random-walks-in-the-orthant.md) in $\mathbb Z_+^d$ with transition probabilities $p(\Lambda, \Delta)$ is a vector $w \in \mathbb R^d$ with nonnegative entries for which there is $\gamma > 0$ such that for every nonempty $\Lambda \subseteq \{1, \dots, d\}$

$$
\sum_{\Delta \in \{-1,0,1\}^d} (w^{\mathsf T} \Delta)\, p(\Lambda, \Delta) \le -\gamma .
$$

In words, at every state other than the origin the expected change of $w^{\mathsf T} z$ in one step is at most $-\gamma$. No condition is imposed at the origin, where $\Lambda = \varnothing$.

As the transition probabilities are rational, a walk that has a linear Lyapunov function has one whose entries are nonnegative integers. For a given vector $w$ with nonnegative integer entries it is decidable whether $w$ is a linear Lyapunov function for a given walk, and the largest possible $\gamma$ is then a computable positive rational number.

## Depends on

- [Constrained homogeneous random walks in the orthant](constrained-homogeneous-random-walks-in-the-orthant.md)

## Expansion

A good expansion first compares the definition with the one in Section 3 of Gamarnik's paper, then gives the rational solution of a system of linear inequalities with rational coefficients as a separate step.

## Sources

- D. Gamarnik, *On the Undecidability of Computing Stationary Distributions and Large Deviation Rates for Constrained Random Walks*, Mathematics of Operations Research 32(2) (2007), 257–265, <https://doi.org/10.1287/moor.1060.0247>, Section 3, in the numbering of arXiv:math/0204268v1 (not read; unverified), for linear Lyapunov functions.

The statement on integer entries is derived here.
