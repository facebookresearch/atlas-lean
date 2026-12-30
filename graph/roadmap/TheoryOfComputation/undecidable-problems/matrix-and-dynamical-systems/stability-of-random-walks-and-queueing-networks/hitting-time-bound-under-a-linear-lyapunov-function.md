# Hitting time of the origin under a linear Lyapunov function

Let $(Q(t))_{t\ge0}$ be the [Markov chain](constrained-homogeneous-random-walks.md) of a constrained homogeneous random walk in $\mathbb Z_+^d$, $d\ge1$, that has a [linear Lyapunov function](linear-lyapunov-functions-for-constrained-walks.md) $w$ with constant $\gamma>0$. Write $E_z$ for the expectation of the chain started at $z$, and put $\sigma=\inf\{t\ge0:Q(t)=0\}$ and $\tau=\inf\{t\ge1:Q(t)=0\}$, with the value $\infty$ if there is no such $t$. Then

$$
E_z[\sigma]\le\frac{w^{\mathsf T}z}{\gamma}\quad(z\in\mathbb Z_+^d),\qquad E_0[\tau]\le1+\frac1\gamma\sum_{i=1}^dw_i .
$$

So from every state the walk reaches the origin with probability $1$, and the mean return time of the origin is finite.

## Depends on

- [Markov chain of a constrained walk](constrained-homogeneous-random-walks.md)
- [Linear Lyapunov functions for constrained random walks](linear-lyapunov-functions-for-constrained-walks.md)

## Proof depends on

- [Drift comparison up to a stopping time](../../../../Probability/markov-chains/foster-lyapunov-criteria/drift-comparison-up-to-a-stopping-time.md), for the first bound
- [Hitting times after an index are stopping times](../../../../Probability/martingales/stopping-times-and-martingale-problems/hitting-times-after-an-index-are-stopping-times.md), for $\sigma$ as a stopping time of the natural filtration
- [Monotone convergence theorem](../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md), for the passage from $\min(\sigma,n)$ to $\sigma$ in the second bound
- [Markov property, set-integral form](../../../../Probability/markov-chains/markov-and-strong-markov-properties/markov-set-integral-shift.md), at time $1$, for the second bound

## Expansion

Compare the bound with the use of linear Lyapunov functions in Section 3 of the cited article.

## Sources

- D. Gamarnik, *On the Undecidability of Computing Stationary Distributions and Large Deviation Rates for Constrained Random Walks*, Mathematics of Operations Research 32(2) (2007), 257–265, <https://doi.org/10.1287/moor.1060.0247>, Section 3, in the numbering of arXiv:math/0204268v1 (not read; unverified): background.

The statement in this form and its proof are derived here.
