# Which monomials survive in the lexicographic quotient basis?

Let $k$ be any field and $A$ a nonempty finite set of distinct points in $k^n$, $n\ge1$. In $k[X_1,\ldots,X_n]$ let $I(A)$ consist of the polynomials zero at every point of $A$. Use lexicographic order with $X_1$ **least** and $X_n$ greatest. The recursively constructed $D(A)$ is exactly the set of exponents of standard monomials: $\alpha\in D(A)$ if and only if $X^\alpha$ is not the leading monomial of any nonzero element of $I(A)$. The residue classes

$$\{X^\alpha+I(A):\alpha\in D(A)\}$$

form a $k$-vector space basis of $k[X_1,\ldots,X_n]/I(A)$. Thus in dimension $n>1$ the allowed first-variable powers for a fixed tail exponent $\gamma$ run from zero up to, but not including, the number of first-coordinate fibers whose staircase contains $\gamma$. No Cartesian-product condition on $A$ is imposed.

## Depends on

- [The staircase assigned to a finite set of rational points](fiber-recursion.md)
- [Monomial order](../../gr-bner-bases/monomial-order.md)
- [Multivariate polynomials over a commutative semiring](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Quotient ring of a commutative ring by an ideal](../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Free module](../../../../LinearAlgebra/bases-and-dimension/free-module.md), for the notion of a basis.

## Proof depends on

- [Vanishing polynomials at the exterior corners](corner-relations.md)
- [Finite exponent staircases and their outside corners](staircases-and-corners.md)
- [Division algorithm for multivariate polynomials](../../gr-bner-bases/division-algorithm.md)
- [Ideal membership by remainder zero](../../gr-bner-bases/mem-iff-remainder-eq-zero.md)
- [Adding staircases by summing column heights](adding-columns.md), with the fiber recursion, for the count $|D(A)|=|A|$.
- [Distinct maximal ideals are comaximal](../../../commutative-rings/ideals-and-ideal-operations/operations-on-ideals/distinct-maximal-ideals-are-comaximal.md), for the maximal ideals of the distinct points of $A$.
- [Chinese remainder theorem for pairwise comaximal ideals](../../../commutative-rings/ideals-and-ideal-operations/operations-on-ideals/chinese-remainder-theorem-for-rings.md), for $\dim_k k[X_1,\ldots,X_n]/I(A)=|A|$: evaluation at the points of $A$ is onto $k^A$.

The corner relations, multiplied by monomials and combined with the translate description of the complement of $D(A)$, show that every exponent outside $D(A)$ is the leading monomial of an element of $I(A)$; the division algorithm then shows that the classes of $X^\alpha$ with $\alpha\in D(A)$ span the quotient. They are linearly independent, and $D(A)$ is exactly the set of standard exponents, because both counts equal $|A|$.

## Related results

- [Generator minus its representation in a monomial basis](../interpolation-defect.md)

## Sources

- Mathias Lederer, [*The vanishing ideal of a finite set of closed points in affine space*](https://arxiv.org/pdf/math/0604133v2), J. Pure Appl. Algebra 212 (2008), 1116–1133; arXiv:math/0604133v2, §1, pp. 3–5; §4, pp. 8–9; §6, Theorem 1 and the quotient-basis argument in the proof of its Corollary, p. 10.
