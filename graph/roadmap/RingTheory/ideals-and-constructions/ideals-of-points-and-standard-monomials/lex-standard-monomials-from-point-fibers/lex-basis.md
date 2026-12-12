# Which monomials survive in the lexicographic quotient basis?

Let $k$ be any field and $A$ a nonempty finite set of distinct points in $k^n$, $n\ge1$. In $k[X_1,\ldots,X_n]$ let $I(A)$ consist of the polynomials zero at every point of $A$. Use lexicographic order with $X_1$ **least** and $X_n$ greatest. The recursively constructed $D(A)$ is exactly the set of exponents of standard monomials: $\alpha\in D(A)$ if and only if $X^\alpha$ is not the leading monomial of any nonzero element of $I(A)$. The residue classes

$$\{X^\alpha+I(A):\alpha\in D(A)\}$$

form a $k$-vector space basis of $k[X_1,\ldots,X_n]/I(A)$. Thus in dimension $n>1$ the allowed first-variable powers for a fixed tail exponent $\gamma$ run from zero up to, but not including, the number of first-coordinate fibers whose staircase contains $\gamma$. No Cartesian-product condition on $A$ is imposed.

## Depends on

- [The staircase assigned to a finite set of rational points](fiber-recursion.md)
- [Monomial order](../../gr-bner-bases/monomial-order.md)
- [Gröbner basis](../../gr-bner-bases/is-groebner-basis.md)
- [Quotient ring of a commutative ring by an ideal](../../../commutative-rings/quotient-ring.md)

## Proof depends on

- [Vanishing polynomials at the exterior corners](corner-relations.md)
- [Finite exponent staircases and their outside corners](staircases-and-corners.md)
- [Division algorithm for multivariate polynomials](../../gr-bner-bases/division-algorithm.md)
- [Ideal membership by remainder zero](../../gr-bner-bases/mem-iff-remainder-eq-zero.md)

The corner relations are starting points for Lederer’s induction, not an assumption that the interpolants already form a Gröbner basis; the leading-term result of Theorem 1 is needed before applying the standard-monomial basis argument.

## Expansion

Identify the recursively determined staircase with the quotient basis using Lederer, §6, Theorem 1 and the basis argument on p. 10.

## Related results

- [Generator minus its representation in a monomial basis](../interpolation-defect.md)
- [Generators of the multiset-grid ideal and its unique bounded remainder](https://github.com/facebookresearch/atlas-lean/blob/5c9784419f7b8de38ad50545c8421d8f6928be27/graph/roadmap/RingTheory/ideals-and-constructions/ideals-of-points-and-standard-monomials/vanishing-ideals-of-cartesian-multiset-grids/generators-and-normal-form.md)
- [The coordinate polynomials form a Gröbner basis for every monomial order](https://github.com/facebookresearch/atlas-lean/blob/5c9784419f7b8de38ad50545c8421d8f6928be27/graph/roadmap/RingTheory/ideals-and-constructions/ideals-of-points-and-standard-monomials/vanishing-ideals-of-cartesian-multiset-grids/universal-groebner-basis.md)

## Sources

- Mathias Lederer, [*The vanishing ideal of a finite set of closed points in affine space*](https://arxiv.org/pdf/math/0604133v2), J. Pure Appl. Algebra 212 (2008), 1116–1133; arXiv:math/0604133v2, §1, pp. 3–5; §4, pp. 8–9; §6, Theorem 1 and the quotient-basis argument in the proof of its Corollary, p. 10.
