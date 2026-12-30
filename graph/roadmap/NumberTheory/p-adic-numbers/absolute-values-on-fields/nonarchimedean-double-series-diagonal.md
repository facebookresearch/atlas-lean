# Diagonal summation of non-archimedean double series

Let $K$ be a [field](../../../Algebra/rings-and-fields/field.md) [complete](../../../Topology/uniform-spaces/complete-space.md) for a nontrivial non-archimedean absolute value $|\cdot|$ (an absolute value satisfying $|x + y| \le \max(|x|, |y|)$ for all $x, y \in K$). If $(a_{mn})_{m, n \ge 0}$ is a doubly indexed family in $K$ satisfying $a_{mn} \to 0$ as $\max(m, n) \to \infty$, then

$$
\sum_{m \ge 0} \sum_{n \ge 0} a_{mn} = \sum_{\ell \ge 0} \sum_{m + n = \ell} a_{mn}.
$$

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [The axioms of an absolute value](../../../Analysis/normed-groups-and-fields/absolute-values-on-a-semiring/the-axioms-of-an-absolute-value.md)
- [Complete uniform space](../../../Topology/uniform-spaces/complete-space.md)
- [Sum over a finite set](../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)

## Proof depends on

- [Interchange of summation in non-archimedean double series](nonarchimedean-double-series-interchange.md)
- [Sum over a finite Cartesian product](../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum-prod-type.md)
- [Sum over a union of pairwise disjoint finite sets](../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum-bi-union.md)
- [Ultrametric bound for finite sums](ultrametric-bound-for-finite-sums.md)
- [Squeeze theorem for limits in an order topology](../../../Analysis/sequences-and-series/limits-of-real-sequences/squeeze.md)

## Sources

- Keith Conrad, *Infinite series in $p$-adic fields*, expository notes, <https://kconrad.math.uconn.edu/blurbs/gradnumthy/infseriespadic.pdf> (PDF SHA-256 `2b6789abb4b3e5b762b493fbf59a667bd0173f6212556098b3a6c76f9ef10e5d`; undated text, file dated 2025-09-05), Section 2, Corollary 2.10, pp. 6–7.
