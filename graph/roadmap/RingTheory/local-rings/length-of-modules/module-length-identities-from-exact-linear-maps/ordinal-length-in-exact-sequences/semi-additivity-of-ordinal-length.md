# Semi-additivity of ordinal length

Let $R$ be a ring and let $0\to N\xrightarrow{i} M\xrightarrow{\pi} Q\to0$ be an exact sequence of Noetherian $R$-modules. For such a module $X$, order its submodules by reverse inclusion. If $H$ is a submodule, give it the ordinal rank

$$
h_X(H)=\sup_{H\subsetneq J\subseteq X}\bigl(h_X(J)+1\bigr),
$$

where $J$ runs over submodules and the empty supremum is zero. Write $\ell_R(X)=h_X(0)$.

**Theorem.** The middle term has ordinal length bounded as follows:

$$
\ell_R(Q)+\ell_R(N)\ \le\ \ell_R(M)\ \le\ \ell_R(Q)\mathbin{\oplus}\ell_R(N).
$$

The left addition concatenates well-orders, with the order for $Q$ first. On the right, $\oplus$ denotes the natural (shuffle) sum: use the same decreasing list of exponents in both Cantor normal forms, inserting zero coefficients as needed, and add the coefficients for each exponent. If $\pi$ has an $R$-linear right inverse, then $\ell_R(M)=\ell_R(Q)\mathbin{\oplus}\ell_R(N)$.

## Depends on

- [A module is Noetherian iff every increasing chain of submodules stabilizes](../../../../noetherian-and-artinian-rings/noetherian-acc.md) gives the well-founded relation used for $h_X$: a predecessor of $H$ is a strictly larger [Submodule](../../../../../Algebra/modules/submodule.md).
- [Level of a well-founded partial order](../../../../../SetTheory/infinitary-combinatorics/aronszajn-suslin-and-special-trees/trees-in-set-theory/level-of-a-well-founded-partial-order.md) uses ordinal height in a well-founded strict order; for reverse inclusion the zero submodule is the greatest element, so it is its rank, not the rank of $X$ itself in this order, that defines length (v1, §§2.2, 3, pp. 4, 6).
- [Exact pair of maps and exact sequences of groups](../../../../../Algebra/modules/exact-sequence-groups.md) gives the image–kernel condition on the underlying additive maps: $i$ is injective, $\pi$ is surjective and $i(N)=\ker(\pi)$; a splitting is a [Linear map](../../../../../Algebra/modules/linear-map.md) $s:Q\to M$ with $\pi s=\mathrm{id}_Q$.
- Ordinary ordinal addition is order-sensitive; the natural sum instead keeps every Cantor exponent contributed by either summand (v1, §2.1, p. 3).

## Proof depends on


- By the [First isomorphism theorem for modules](../../../../../Algebra/modules/first-isomorphism-theorem-modules.md), $M/i(N)\cong Q$; the submodules containing $i(N)$ correspond to those of $Q$, and those inside $i(N)$ to those of $N$, so Lemma 2.5 applied to these two consecutive intervals gives the lower bound (v1, pp. 4–6).
- With $N$ identified with its image in $M$, the map $H\mapsto(H\cap N,\pi(H))$ strictly preserves the reverse-inclusion order, so Theorem 2.8 bounds the rank by that in the product order (v1, pp. 5–6).
- Theorem 12.2 computes that product rank by the natural sum; when the sequence splits, pairs of submodules also embed back by taking their direct sum inside $M$, giving equality on the right (v1, pp. 6, 27).
- [Rank bound for consecutive suborders](rank-bound-for-consecutive-suborders.md)
- [Rank bound for strictly increasing maps](rank-bound-for-strictly-increasing-maps.md)
- [Ordinal rank in a product order](ordinal-rank-in-product-orders.md)

## Expansion

- **Lower bound.** Identify the submodules containing $i(N)$ with the submodules of $Q$ via the quotient, and the submodules contained in $i(N)$ with those of $N$ via $i$. In reverse inclusion these are consecutive intervals. Apply the consecutive-suborder rank bound at $0_M$, using the ranks of $0_Q$ and $0_N$ in the two interval identifications. The quotient rank is the left summand in ordinary ordinal addition.
- **Upper bound.** Verify that $H\mapsto(i^{-1}(H),\pi(H))$ strictly preserves order from the reverse-inclusion submodule order of $M$ to the coordinatewise product of the reverse-inclusion submodule orders of $N$ and $Q$. It sends $M$ to the least pair $(N,Q)$ and $0_M$ to $(0_N,0_Q)$. Apply rank comparison and then the pointwise product formula at that zero pair.
- **Split case.** For an $R$-linear section $s:Q\to M$ of $\pi$, verify that $(A,B)\mapsto i(A)+s(B)$ strictly preserves order from the same product back to the submodule order of $M$. This map sends $(N,Q)$ to $M$ and $(0_N,0_Q)$ to $0_M$. Use rank comparison and the product formula to obtain the reverse of the upper bound.

## Sources

- Hans Schoutens, [*The theory of ordinal length*](https://doi.org/10.1007/s13366-014-0229-z), Beitr. Algebra Geom. 57 (2016), no. 1, 67–118. Locators refer to [arXiv:1309.6694v1](https://arxiv.org/abs/1309.6694v1): ordinal sums in §2.1, p. 3; height rank and Lemma 2.5, pp. 4–5; Theorem 2.8, p. 5; module length and Theorem 3.1, equation (9), p. 6; Theorem 12.2, p. 27.
