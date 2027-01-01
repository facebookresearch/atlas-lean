# Recovering height-two generators from the signed maximal minors

Let $K$ be a field and $S=K[x_1,\ldots,x_s]$. Suppose the ideal
$I=(f_1,\ldots,f_n)$ has height two, where $n\ge 2$. Thus $I$ is proper
and the least height of a prime containing it is two. Let $A$ be an
$n\times(n-1)$ matrix over $S$ whose columns form an $S$-basis of the
module of relations

$$
\left\{v\in S^n:\sum_{i=1}^n f_i v_i=0\right\}.
$$

Write $A_{\widehat i}$ for the square matrix obtained by deleting row
$i$ and keeping the other rows in order. There is a single unit $u\in S$
such that

$$
(-1)^{i+1}\det A_{\widehat i}=u f_i\qquad (1\le i\le n).
$$

In particular the maximal minors of $A$ generate $I$. The conclusion
uses one common factor for the whole list, not a separate choice of
unit for each generator. No grading is required.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Multivariate polynomials](../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/README.md)
- [Height of a prime ideal](../../local-rings/krull-dimension/height-of-prime-ideal.md)
- [Free module](../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Minor ideal](../../../LinearAlgebra/multilinear-algebra/coefficient-ideals-and-determinantal-ideals/minor-ideal.md)
- [Unit in a ring](../../../GroupTheory/semigroups-and-monoids/ring-unit.md)

## Proof depends on

- [Expansion of a determinant along a row](../../../Analysis/calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/determinant-expansion-along-a-row.md), applied to a transpose for expansion along the first column.
- [Determinant of a product by minors](../../../LinearAlgebra/determinants-and-matrix-identities/compound/det-mul-eq-sum-minors.md), for the square product after deleting a row.
- [Unique factorization in polynomial rings](../../factorization-domains/factorization-in-polynomial-rings/polynomial-ring-over-a-ufd-is-a-ufd.md)
- [Hilbert basis theorem](../../noetherian-and-artinian-rings/hilbert-basis-theorem.md)
- [Krull's principal ideal theorem](../../local-rings/krull-principal-ideal-theorem.md)

## Expansion

Check the row and sign conventions against the source. Separate
proportionality over the fraction field from the assertion that the
factor is a unit in the polynomial ring.

## Sources

- A. Ficarra, J. Herzog, D. I. Stamate and V. Trivedi, *The canonical
  trace of determinantal rings*, Archiv der Mathematik 123 (2024),
  487–497, arXiv:2212.00393v2, p. 7, for the Hilbert–Burch presentation
  in the graded application. The signed formula under the stated
  relation hypothesis is derived here.
