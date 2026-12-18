# Interchange of summation in non-archimedean double series

Let $K$ be a [field](../../../Algebra/rings-and-fields/field.md) [complete](../../../Topology/uniform-spaces/complete-space.md) for a nontrivial non-archimedean absolute value $|\cdot|$ (an absolute value satisfying $|x + y| \le \max(|x|, |y|)$ for all $x, y \in K$). If $(a_{mn})_{m, n \ge 0}$ is a doubly indexed family in $K$ satisfying $a_{mn} \to 0$ as $\max(m, n) \to \infty$, then both iterated series $\sum_{m \ge 0} \sum_{n \ge 0} a_{mn}$ and $\sum_{n \ge 0} \sum_{m \ge 0} a_{mn}$ converge in $K$ and equal $\lim_{N \to \infty} \sum_{m=0}^N \sum_{n=0}^N a_{mn}$.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Complete uniform space](../../../Topology/uniform-spaces/complete-space.md)

## Proof depends on

None.

## Expansion

- Prove that a series $\sum_{n \ge 0} a_n$ in $K$ converges if and only if $a_n \to 0$ (Conrad, 2025, Section 2, p. 1).
- Prove that for every convergent series $\sum_{n \ge 0} a_n$ in $K$, $|\sum_{n \ge 0} a_n| \le \max_{n \ge 0} |a_n|$ (Conrad, 2025, Section 2, Theorem 2.1, pp. 1–2).

## Sources

- Keith Conrad, *Infinite series in $p$-adic fields*, expository notes, <https://kconrad.math.uconn.edu/blurbs/gradnumthy/infseriespadic.pdf> (PDF SHA-256 `2b6789abb4b3e5b762b493fbf59a667bd0173f6212556098b3a6c76f9ef10e5d`; undated text, file dated 2025-09-05), Section 2, Theorem 2.9, pp. 5–6.
