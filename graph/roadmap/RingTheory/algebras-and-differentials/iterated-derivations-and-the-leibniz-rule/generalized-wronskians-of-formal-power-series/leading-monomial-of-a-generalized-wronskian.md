# Leading monomial of a generalized Wronskian

**Lemma (Bostan and Dumas, proof of Theorem 3, pp. 4–5).** Let $K$ be a field of characteristic zero, let $m,n\geq 1$, and let $g_1,\ldots,g_n$ be nonzero series in $K[[x_1,\ldots,x_m]]$. For each $j$, let $M_j$ be the term of $g_j$ with lexicographically least exponent, including its coefficient. Suppose the exponents of the $M_j$ are pairwise distinct. Fix row multi-indices $\alpha^{(s)}\in\mathbb N^m$ with $\sum_{i=1}^m\alpha_i^{(s)}\leq s$ for $0\leq s<n$, and write $W$ for the generalized Wronskian with this fixed choice. If $W(M_1,\ldots,M_n)\ne 0$, then it is the leading monomial of $W(g_1,\ldots,g_n)$ in the same lexicographic order.

## Depends on

- [Generalized Wronskian for a choice of mixed partial derivatives](determinant-of-iterated-partials.md), with the same row operators used for both determinants.

## Proof depends on

- [Falling-factorial formula for a generalized Wronskian of monomials](generalized-wronskian-of-monomials.md), for the single exponent obtained from a fixed tuple of input monomials.

## Proof

Write each $g_j$ as $M_j$ plus its higher terms and expand the determinant by multilinearity in the columns. In every contribution other than $W(M_1,\ldots,M_n)$, at least one input exponent is lexicographically larger and none is smaller. In each surviving product of differentiated monomials the same sum of row multi-indices is subtracted from the sum of the input exponents. The other contributions therefore have strictly larger exponents and cannot cancel the nonzero monomial $W(M_1,\ldots,M_n)$.

## Sources

- Alin Bostan and Philippe Dumas, [*Wronskians and linear independence*](https://doi.org/10.4169/000298910X515785), *The American Mathematical Monthly* **117** (2010), no. 8, 722–727. [arXiv:1301.6598v1](https://arxiv.org/pdf/1301.6598v1), p. 4, opening of the proof of Theorem 3 for the lexicographic convention, and p. 5, first paragraph for the multilinearity argument.
