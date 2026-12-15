# A nonempty finite-type subshift carries a stationary measure

Let $D\geq 1$, let $A$ be a finite alphabet, let $U\subset\mathbb Z^D$ be finite, and let $W\subseteq A^U$. Define the finite-type subshift

$$\langle W\rangle=\left\{x\in A^{\mathbb Z^D}:x|_{v+U},\text{ translated back to }U,\text{ lies in }W\text{ for every }v\in\mathbb Z^D\right\}.$$

If $\langle W\rangle$ is nonempty, then there is a Borel probability measure $\mu$ on $A^{\mathbb Z^D}$ that is invariant under every translation by $\mathbb Z^D$ and satisfies $\mu(\langle W\rangle)=1$.

This is the multidimensional Krylov–Bogolyubov argument. Starting from a point of $\langle W\rangle$, average its point masses over larger and larger centered boxes in $\mathbb Z^D$. A weak limit is supported on the closed subshift, and translating a box changes only a boundary whose proportion tends to zero, so the limit is invariant under every translation.

## Depends on

- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Law of a random element](../../../Probability/foundations/probability-measures/probability-measure-map.md)

## Proof depends on

- [Probability measures carried by a compact set](../../../Dynamics/ergodic-theory/invariant-laws-and-extensions/is-compact-set-of-measure-eq-one.md): weak compactness supplies a cluster point of the box-averaged point masses while preserving support on the closed subshift

## Informally uses

- [Krylov–Bogolyubov theorem](../../../Dynamics/ergodic-theory/krylov-bogolyubov.md)

## Sources

- M. Pivato, *Building a stationary stochastic process from a finite-dimensional marginal*, Canadian Journal of Mathematics 53 (2001), 382–413, [doi:10.4153/CJM-2001-016-3](https://doi.org/10.4153/CJM-2001-016-3), Section 2.1, proof of Theorem 1, p. 387 (p. 8 of [arXiv:math/0108081v1](https://arxiv.org/abs/math/0108081v1)). The forward implication invokes the Krylov–Bogolyubov theorem to obtain a stationary probability measure supported on the nonempty finite-type subshift.
