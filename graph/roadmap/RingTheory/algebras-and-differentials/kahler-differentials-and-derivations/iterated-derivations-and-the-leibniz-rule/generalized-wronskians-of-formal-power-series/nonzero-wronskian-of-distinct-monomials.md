# A nonzero generalized Wronskian for monomials with distinct exponents

Let $K$ be a field of characteristic zero and $m,n\geq 1$. Choose pairwise distinct vectors $d_1,\ldots,d_n\in\mathbb N^m$ and nonzero scalars $c_1,\ldots,c_n\in K$. Put $M_j=c_j\prod_{i=1}^m x_i^{d_{ji}}$, where $d_{ji}$ is coordinate $i$ of $d_j$.

There exist multi-indices $\alpha^{(0)},\ldots,\alpha^{(n-1)}\in\mathbb N^m$ satisfying

$$
\sum_{i=1}^m\alpha^{(s)}_i\leq s\qquad (0\leq s<n)
$$

such that, for the ordinary mixed formal derivatives $\Delta_s=\prod_{i=1}^m\partial_{x_i}^{\alpha^{(s)}_i}$,

$$
\det\bigl(\Delta_s(M_j)\bigr)_{0\leq s<n,\;1\leq j\leq n}\ne 0
\qquad\text{in }K[[x_1,\ldots,x_m]].
$$

## Depends on

- [Generalized Wronskian for a choice of mixed partial derivatives](determinant-of-iterated-partials.md), with the identity in row zero.
- [Field theory reading route](../../../../../FieldTheory/extensions-and-closure/field-theory-reading-route.md), under Prerequisites, for characteristic zero.

## Proof depends on

- [Falling-factorial rows of bounded degree with nonzero determinant](falling-factorial-rows-with-nonzero-determinant.md), for the choice of the $\alpha^{(s)}$. As $K$ has characteristic zero, the vectors $d_j$ stay distinct in $K^m$.
- [The generalized Wronskian of monomials as a determinant of falling factorials](generalized-wronskian-of-monomials.md), for the transfer from the determinant of falling factorials to the Wronskian.

## Expansion

Source check: compare the statement with the monomial case of the proof of Theorem 3 at the place cited below. The two steps of the proof have pages of their own.

## Sources

- Alin Bostan and Philippe Dumas, [*Wronskians and linear independence*](https://doi.org/10.4169/000298910X515785), *The American Mathematical Monthly* **117** (2010), no. 8, 722–727. Monomial case of the proof of Theorem 3, [arXiv:1301.6598v1](https://arxiv.org/pdf/1301.6598v1), pp. 4–5, with the Vandermonde argument on p. 5 (not read; unverified).
