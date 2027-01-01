# Interchange of summation in non-archimedean double series

Let $K$ be a [field](../../../Algebra/rings-and-fields/field.md) [complete](../../../Topology/uniform-spaces/complete-space.md) for a nontrivial non-archimedean absolute value $|\cdot|$ (an absolute value satisfying $|x + y| \le \max(|x|, |y|)$ for all $x, y \in K$). If $(a_{mn})_{m, n \ge 0}$ is a doubly indexed family in $K$ satisfying $a_{mn} \to 0$ as $\max(m, n) \to \infty$, then both iterated series $\sum_{m \ge 0} \sum_{n \ge 0} a_{mn}$ and $\sum_{n \ge 0} \sum_{m \ge 0} a_{mn}$ converge in $K$ and equal $\lim_{N \to \infty} \sum_{m=0}^N \sum_{n=0}^N a_{mn}$.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [The axioms of an absolute value](../../../Analysis/normed-groups-and-fields/absolute-values-on-a-semiring/the-axioms-of-an-absolute-value.md)
- [Topology induced by an absolute value](induced-topology.md)
- [Complete uniform space](../../../Topology/uniform-spaces/complete-space.md)

## Proof depends on

- [Open subgroups as a neighbourhood basis](../../../Topology/topological-groups/nonarchimedean-topological-groups/open-subgroups-as-a-neighbourhood-basis.md), for the additive group of $K$
- [The cofinite identity test](../../../Topology/infinite-sums/nonarchimedean-convergence-of-infinite-products/the-cofinite-identity-test.md), written additively: a family in $K$ has an unconditional sum exactly when all but finitely many of its terms lie in each neighbourhood of $0$
- [Convergence of finite partial products](../../../Topology/infinite-sums/infinite-products-along-a-summation-filter/convergence-of-finite-partial-products.md), written additively, for unconditional sums over $\mathbb{N}\times\mathbb{N}$
- [Convergence along natural initial intervals](../../../Topology/infinite-sums/initial-products-of-an-unconditional-product/convergence-along-natural-initial-intervals.md), written additively

## Sources

- Keith Conrad, *Infinite series in $p$-adic fields*, expository notes, <https://kconrad.math.uconn.edu/blurbs/gradnumthy/infseriespadic.pdf> (PDF SHA-256 `2b6789abb4b3e5b762b493fbf59a667bd0173f6212556098b3a6c76f9ef10e5d`; undated text, file dated 2025-09-05), Section 2, Theorem 2.9, pp. 5–6.
