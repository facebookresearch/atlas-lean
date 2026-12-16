# The quotient of the multiset-grid ideal and its dimension

Write $A=F[x_1,\ldots,x_n]$ with $F$ a field and $n\geq1$. For finite nonempty $S_i\subset F$ with positive weights $m_i(a)$, the map taking the class of $f$ to all its local classes identifies $A/I(S)$ with the finite product of $A/I(s,m(s))$ for $s\in S$. Its dimension over $F$ is

$$\sum_{s\in S}\prod_{i=1}^n m_i(s_i)=\prod_{i=1}^n d_i,\qquad d_i=\sum_{a\in S_i}m_i(a).$$

## Depends on

- [The ideal and coordinate polynomials of a Cartesian multiset grid](multiset-grid.md)
- [Vanishing of a box of coefficients at one point](point-box-ideal.md)
- [Quotient ring of a commutative ring by an ideal](../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Any two bases are indexed by sets of the same cardinality](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/mk-eq-mk-of-basis.md)

## Proof depends on

- [Point-box ideals at distinct grid points are comaximal](comaximal-point-ideals.md)
- [Chinese remainder theorem as an algebra isomorphism](../../chinese-remainder-theorem-for-polynomial-quotien/quotient-inf-alg-equiv-pi-quotient.md)
- [A shifted monomial basis for the quotient at one point](local-quotient-basis.md)
- [Any two bases are indexed by sets of the same cardinality](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/mk-eq-mk-of-basis.md)

## Expansion

Apply the Chinese remainder isomorphism to the pairwise comaximal point ideals. For the dimension calculation assemble the local bases in the finite product and distribute the product of sums over the Cartesian support.

## Sources

- G. Kós and L. Rónyai, [*Alon’s Nullstellensatz for multisets*](https://arxiv.org/pdf/1008.2901v2), arXiv:1008.2901v2 (23 September 2011), §2, equation (6) and its proof, p. 5. Published in *Combinatorica* 32 (2012), 589–605.
