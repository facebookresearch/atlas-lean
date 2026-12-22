# Cauchy product of convergent non-archimedean series

Let $K$ be a [field](../../../Algebra/rings-and-fields/field.md) [complete](../../../Topology/uniform-spaces/complete-space.md) for a nontrivial non-archimedean absolute value $|\cdot|$ (an absolute value satisfying $|x + y| \le \max(|x|, |y|)$ for all $x, y \in K$). If $\sum_{m \ge 0} a_m$ and $\sum_{n \ge 0} b_n$ converge in $K$, then the Cauchy product series $\sum_{\ell \ge 0} \bigl(\sum_{m + n = \ell} a_m b_n\bigr)$ converges in $K$ and satisfies

$$
\left(\sum_{m \ge 0} a_m\right)\left(\sum_{n \ge 0} b_n\right) = \sum_{\ell \ge 0} \sum_{m + n = \ell} a_m b_n.
$$

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Complete uniform space](../../../Topology/uniform-spaces/complete-space.md)

## Proof depends on

- [Diagonal summation of non-archimedean double series](nonarchimedean-double-series-diagonal.md)

## Expansion

- Prove that if $\sum_{n \ge 0} a_n$ converges in $K$ and $c \in K$, then $\sum_{n \ge 0} c a_n$ converges in $K$ to $c \sum_{n \ge 0} a_n$ (Conrad, 2025, Section 2, Theorem 2.2, p. 2).
- Prove that if $\sum_{m \ge 0} a_m$ and $\sum_{n \ge 0} b_n$ converge in $K$, then $a_m b_n \to 0$ as $\max(m, n) \to \infty$ (Conrad, 2025, Section 2, proof of Corollary 2.11, p. 8).

## Sources

- Keith Conrad, *Infinite series in $p$-adic fields*, expository notes, <https://kconrad.math.uconn.edu/blurbs/gradnumthy/infseriespadic.pdf> (PDF SHA-256 `2b6789abb4b3e5b762b493fbf59a667bd0173f6212556098b3a6c76f9ef10e5d`; undated text, file dated 2025-09-05), Section 2, Corollary 2.11, pp. 7–8.
