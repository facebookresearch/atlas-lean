# Diagonal summation of non-archimedean double series

Let $K$ be a [field](../../../Algebra/rings-and-fields/field.md) [complete](../../../Topology/uniform-spaces/complete-space.md) for a nontrivial non-archimedean absolute value $|\cdot|$ (an absolute value satisfying $|x + y| \le \max(|x|, |y|)$ for all $x, y \in K$). If $(a_{mn})_{m, n \ge 0}$ is a doubly indexed family in $K$ satisfying $a_{mn} \to 0$ as $\max(m, n) \to \infty$, then

$$
\sum_{m \ge 0} \sum_{n \ge 0} a_{mn} = \sum_{\ell \ge 0} \sum_{m + n = \ell} a_{mn}.
$$

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Complete uniform space](../../../Topology/uniform-spaces/complete-space.md)

## Proof depends on

- [Interchange of summation in non-archimedean double series](nonarchimedean-double-series-interchange.md)

## Expansion

- Prove that if $a_{mn} \to 0$ in a complete non-archimedean field $K$ as $\max(m, n) \to \infty$, then the partial diagonal sums $\sum_{\ell=0}^N \sum_{m+n=\ell} a_{mn}$ differ from the square partial sums $\sum_{m=0}^N \sum_{n=0}^N a_{mn}$ by a finite sum of terms $a_{mn}$ with $\max(m, n) \ge N/2$, hence by an element of norm at most $\sup_{\max(m, n) \ge N/2} |a_{mn}|$ (Conrad, 2025, Section 2, proof of Corollary 2.10, p. 7).

## Sources

- Keith Conrad, *Infinite series in $p$-adic fields*, expository notes, <https://kconrad.math.uconn.edu/blurbs/gradnumthy/infseriespadic.pdf> (PDF SHA-256 `2b6789abb4b3e5b762b493fbf59a667bd0173f6212556098b3a6c76f9ef10e5d`; undated text, file dated 2025-09-05), Section 2, Corollary 2.10, pp. 6–7.
