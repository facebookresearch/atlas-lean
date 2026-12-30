# Cauchy product of convergent non-archimedean series

Let $K$ be a [field](../../../Algebra/rings-and-fields/field.md) [complete](../../../Topology/uniform-spaces/complete-space.md) for a nontrivial non-archimedean absolute value $|\cdot|$ (an absolute value satisfying $|x + y| \le \max(|x|, |y|)$ for all $x, y \in K$). If $\sum_{m \ge 0} a_m$ and $\sum_{n \ge 0} b_n$ converge in $K$, then the Cauchy product series $\sum_{\ell \ge 0} \bigl(\sum_{m + n = \ell} a_m b_n\bigr)$ converges in $K$ and satisfies

$$
\left(\sum_{m \ge 0} a_m\right)\left(\sum_{n \ge 0} b_n\right) = \sum_{\ell \ge 0} \sum_{m + n = \ell} a_m b_n.
$$

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [The axioms of an absolute value](../../../Analysis/normed-groups-and-fields/absolute-values-on-a-semiring/the-axioms-of-an-absolute-value.md)
- [Topology induced by an absolute value](induced-topology.md)
- [Complete uniform space](../../../Topology/uniform-spaces/complete-space.md)

## Proof depends on

- [Multiplying a sum by a fixed left factor](../../../Topology/infinite-sums/left-multiplication-preserves-sums/multiplying-a-sum-by-a-fixed-left-factor.md): convergence and value of a series multiplied by a constant in $K$.
- [Products of two families tending to zero](../../../Topology/topological-rings-fields/products-of-two-families-tending-to-zero.md): decay of $a_m b_n$ as $\max(m,n)\to\infty$.
- [Diagonal summation of non-archimedean double series](nonarchimedean-double-series-diagonal.md)

## Sources

- Keith Conrad, *Infinite series in $p$-adic fields*, expository notes, <https://kconrad.math.uconn.edu/blurbs/gradnumthy/infseriespadic.pdf> (PDF SHA-256 `2b6789abb4b3e5b762b493fbf59a667bd0173f6212556098b3a6c76f9ef10e5d`; undated text, file dated 2025-09-05), Section 2, Corollary 2.11, pp. 7–8.
