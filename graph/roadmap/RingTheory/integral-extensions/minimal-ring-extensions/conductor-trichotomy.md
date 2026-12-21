# Conductor criterion for finite minimal ring extensions

Let $R\subsetneq S$ be an inclusion of commutative rings with identity. Write
$M=(R:S)$ for the conductor, an ideal of both rings. The extension is minimal and
$S$ is finite as an $R$-module if and only if $M$ is maximal in $R$ and one of the
following conditions holds. Write $k=R/M$ when $M$ is maximal in $R$.

- **Inert:** $M$ is maximal in $S$, and $k\subseteq S/M$ is a proper field extension
  without a proper intermediate field.
- **Decomposed:** There are distinct maximal ideals $N_1,N_2$ of $S$ with
  $M=N_1\cap N_2$, and both induced maps $k\to S/N_i$ are isomorphisms.
- **Ramified:** Some maximal ideal $N$ of $S$ satisfies $N^2\subseteq M\subsetneq N$,
  the $k$-vector space $S/M$ has dimension two, and $k\to S/N$ is an isomorphism.

In the decomposed case $k\subseteq S/M$ is, up to $k$-algebra isomorphism, the
diagonal inclusion in $k\times k$; in the ramified case it is the inclusion of
constants in $k[T]/(T^2)$.

## Depends on

- [Maximal ideal of a commutative ring](../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/maximal-ideal.md)
- [Minimal extension of commutative rings](minimal.md)
- [Conductor ideal of a subalgebra](../../dedekind-domains/conductor-ideal/conductor-ideal.md)
- [Finitely generated module](../../modules/finitely-generated-module.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [An ideal of a commutative ring with identity is maximal iff the quotient is a field](../../commutative-rings/ideals-and-ideal-operations/maximal-ideal-field.md)
- [Field](../../../Algebra/rings-and-fields/field.md)
- [Ideal of a ring](../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [Three types of minimal ring extension over a field](over-a-field.md)

## Sources

- G. Picavet and M. Picavet-L’Hermitte, [*Étale extensions with finitely many subextensions*](https://arxiv.org/pdf/1509.03868v1), *Bollettino dell’Unione Matematica Italiana* **10** (2017), no. 4, 549–573, DOI `10.1007/s40574-016-0088-7`. Locators in arXiv:1509.03868v1: §2.3, Theorem 2.7 and the quotient identifications immediately following it, p. 7.
