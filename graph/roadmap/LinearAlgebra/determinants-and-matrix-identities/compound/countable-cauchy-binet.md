# Cauchy–Binet with a countable inner index over an adically complete ring

Let $I$ be an ideal of a commutative ring $R$ with identity. Assume $R$ is separated and complete
for the powers of $I$: every compatible family of residues modulo $I^d$, $d\ge 1$, comes from a
unique element of $R$. A family in $R$ is summable here if for each $d\ge 1$ only finitely many
terms are nonzero modulo $I^d$. Its sum is the element with the resulting finite sums as residues.

Let $m,n$ be positive integers. Let $A$ have $m$ rows and columns indexed by
$\mathbb N=\{0,1,\ldots\}$, and let $B$ have rows indexed by $\mathbb N$ and $n$ columns,
all with entries in $R$. Suppose that for every $i,j$ the family
$(A_{it}B_{tj})_{t\in\mathbb N}$ is summable, and set $C_{ij}=\sum_{t\ge 0}A_{it}B_{tj}$.

For $1\le k\le\min(m,n)$, choose $k$ rows $U$ and $k$ columns $V$ of $C$. Write $M[P,Q]$
for the submatrix of $M$ using rows $P$ and columns $Q$, each in increasing order. Then the
family on the right is summable and

$$
\det C[U,V]=\sum_{\substack{T\subseteq\mathbb N\\ |T|=k}}\det A[U,T]\,\det B[T,V].
$$

## Depends on

- [Ideal of a ring](../../../RingTheory/commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Quotient ring of a commutative ring by an ideal](../../../RingTheory/commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Adically complete modules](../../../RingTheory/local-rings/adic-and-derived-completion/adic-completion/adically-complete-module.md), with the ring as a module over itself.
- [Compound](compound.md), for the ordered minors.

## Proof depends on

- [Leibniz formula for the determinant](../determinants-of-matrices/leibniz-formula/det-apply.md)
- [Compound mul](compound-mul.md), for the finite Cauchy–Binet identity over a quotient ring.

## Expansion

The missing steps are finite support of the products of minors modulo each $I^d$ and compatibility
of the resulting sums under reduction to smaller powers.

## Sources

- The countable formula in this form is derived here. The finite identity is `Matrix.compound_mul`
  in `MathlibExt/LinearAlgebra/Matrix/Compound.lean`.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
  `Mathlib/RingTheory/AdicCompletion/Basic.lean`, `IsAdicComplete`, for the completeness convention.
