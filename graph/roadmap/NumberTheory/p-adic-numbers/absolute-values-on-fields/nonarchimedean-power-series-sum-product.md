# Sums and products of convergent non-archimedean power series at a point

Let $K$ be a [field](../../../Algebra/rings-and-fields/field.md) [complete](../../../Topology/uniform-spaces/complete-space.md) for a nontrivial non-archimedean absolute value $|\cdot|$ (an absolute value satisfying $|x + y| \le \max(|x|, |y|)$ for all $x, y \in K$). If $\sum_{n \ge 0} a_n x^n$ and $\sum_{n \ge 0} b_n x^n$ both converge at a point $x \in K$, then

$$
\sum_{n \ge 0} a_n x^n + \sum_{n \ge 0} b_n x^n = \sum_{n \ge 0} (a_n + b_n) x^n, \qquad \left(\sum_{m \ge 0} a_m x^m\right)\left(\sum_{n \ge 0} b_n x^n\right) = \sum_{\ell \ge 0} \left(\sum_{m=0}^\ell a_m b_{\ell - m}\right) x^\ell.
$$

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Complete uniform space](../../../Topology/uniform-spaces/complete-space.md)
- [Nonarchimedean criterion for absolute values](is-nonarchimedean-iff-nat-cast-le-one.md)
- [Topology induced by an absolute value](induced-topology.md)

## Proof depends on

- [Addition along a summation filter](../../../Topology/infinite-sums/addition-along-a-summation-filter.md), with the filter of initial segments of the natural numbers.
- [Cauchy product of convergent non-archimedean series](nonarchimedean-cauchy-product.md)

## Expansion

Check the source for addition of convergent series (§2, Theorem 2.2, p. 2) and the two
evaluation identities (§3, Theorem 3.1, p. 8), including convergence at the point itself.

## Sources

- Keith Conrad, *Infinite series in $p$-adic fields*, expository notes, <https://kconrad.math.uconn.edu/blurbs/gradnumthy/infseriespadic.pdf> (PDF SHA-256 `2b6789abb4b3e5b762b493fbf59a667bd0173f6212556098b3a6c76f9ef10e5d`; undated text, file dated 2025-09-05), Section 3, Theorem 3.1, p. 8.
