# Generators of the multiset-grid ideal and its unique bounded remainder

With $F$ a field, $n\geq1$, and nonempty finite coordinate sets with positive multiplicities, the grid ideal satisfies

$$I(S)=(g_1,\ldots,g_n).$$

For every polynomial $f$ its remainder modulo this ideal with exponents $u_i<d_i$ for all $i$ is unique. It is zero exactly when $f\in I(S)$. Uniqueness concerns the remainder, not the multipliers of the $g_i$.

## Depends on

- [The ideal and coordinate polynomials of a Cartesian multiset grid](multiset-grid.md)
- [Degree-controlled reduction by the coordinate polynomials](degree-controlled-reduction.md)
- [Ideal of a ring](../../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Quotient ring of a commutative ring by an ideal](../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)

## Proof depends on

- [The ideal and coordinate polynomials of a Cartesian multiset grid](multiset-grid.md)
- [Vanishing of a box of coefficients at one point](point-box-ideal.md)
- [Degree-controlled reduction by the coordinate polynomials](degree-controlled-reduction.md)
- [The quotient of the multiset-grid ideal and its dimension](grid-quotient.md)
- [A linearly independent family is no larger than a finite spanning set](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/linear-independent-le-span.md)
- [Any two bases are indexed by sets of the same cardinality](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/mk-eq-mk-of-basis.md)

## Expansion

Each coordinate polynomial lies in every point ideal. Bounded monomials span the quotient by the generated ideal, with at most the product of the $d_i$ elements. Compare the surjection onto the grid quotient of that same dimension. Equality of the ideals and independence of the bounded classes give the uniqueness and membership assertions.

## Sources

- G. Kós and L. Rónyai, [*Alon’s Nullstellensatz for multisets*](https://arxiv.org/pdf/1008.2901v2), arXiv:1008.2901v2 (23 September 2011), §1, inclusion (4), Theorem 1 and Remark 2, p. 3; §2, proof on p. 5. Published in *Combinatorica* 32 (2012), 589–605.
