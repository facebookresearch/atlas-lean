# Explicit High-Rank 3-Tensors

It is open whether there are explicit $n \times n \times n$ tensors of rank $\omega(n)$, that is, rank exceeding every constant multiple of $n$; most tensors have rank of order $n^2$, but the best rank lower bound for an explicit family is about $3n$.

Let $F$ be a field. The rank of a tensor $T \in F^{n} \otimes F^{n} \otimes F^{n}$, given by its $n^3$ coordinates $T_{ijk}$, is the least $r$ such that

$$T = \sum_{l=1}^{r} u_l \otimes v_l \otimes w_l, \qquad u_l, v_l, w_l \in F^n.$$

For $F = \mathbb{F}_2$ the entries are bits; for $F = \mathbb{Q}$ or $F = \mathbb{C}$ the entries are required to be rational numbers written in binary, while the rank is taken over $F$ itself. A family $(T_n)$ is explicit when, in this representation, all entries of $T_n$ are computable by a deterministic algorithm in time polynomial in $n$.

**Question.** For each of $F = \mathbb{F}_2$, $\mathbb{Q}$ and $\mathbb{C}$, is there an explicit family $(T_n)$, $T_n \in F^{n} \otimes F^{n} \otimes F^{n}$, whose rank is not $O(n)$, that is, with $\limsup_{n \to \infty} \mathrm{rank}(T_n)/n = \infty$?

The stronger eventual-growth version asks for $\lim_{n \to \infty} \mathrm{rank}(T_n)/n = \infty$, superlinear rank at every large $n$ rather than along a subsequence; it is also open.

A dimension count shows that over an infinite field most tensors have rank at least $n^3/(3n-2) \ge n^2/3$, and counting gives the analogous statement over finite fields, so the difficulty is explicitness.

## Depends on

- [Tensor rank](../matrix-multiplication-exponent/tensor-rank.md)

## Proof depends on

None.

## What would settle it

A positive answer is an explicit family with $\mathrm{rank}(T_n)/n$ unbounded. Raz shows that the analogous problem in higher dimension, explicit $r$-dimensional tensors with side $n$ and rank $n^{r(1-o(1))}$ for $r$ up to about $\log n/\log\log n$, would give superpolynomial lower bounds for arithmetic formulas. A negative answer would mean every explicit family has rank $O(n)$, with the constant depending on the family.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Alexeev, Forbes and Tsimerman give explicit tensors of rank $3n - O(\log n)$; Håstad proved that computing tensor rank is NP-complete over finite fields and NP-hard over $\mathbb{Q}$, so lower bounds cannot rely on efficient rank computation. For matrix multiplication tensors the known rank lower bounds are only linear in their side length.

## Sources

- B. Alexeev, M. A. Forbes, J. Tsimerman, "Tensor rank: some lower and upper bounds", *CCC 2011*, 283-291, [doi:10.1109/CCC.2011.28](https://doi.org/10.1109/CCC.2011.28).
- R. Raz, "Tensor-rank and lower bounds for arithmetic formulas", *Journal of the ACM* 60(6) (2013), [doi:10.1145/2535928](https://doi.org/10.1145/2535928).
- J. Håstad, "Tensor rank is NP-complete", *Journal of Algorithms* 11(4) (1990) 644-654, [doi:10.1016/0196-6774(90)90014-6](https://doi.org/10.1016/0196-6774(90)90014-6).
- A. Shpilka, A. Yehudayoff, "Arithmetic circuits: a survey of recent results and open questions", *Foundations and Trends in Theoretical Computer Science* 5(3-4) (2010) 207-388, [doi:10.1561/0400000039](https://doi.org/10.1561/0400000039).
