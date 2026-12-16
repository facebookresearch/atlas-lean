# Vanishing polynomials at the exterior corners

Let $A\subset k^n$ be a nonempty finite set of distinct $k$-rational points over a field $k$, with $n\ge2$. Use lexicographic order with $X_1<X_2<\cdots<X_n$. For an exterior corner $\beta=(b,\gamma)\in E(D(A))$, form the set $S(\beta)$ of first coordinates $c$ for which $\gamma\in D(A_c)$. Then $b=|S(\beta)|$. There is a polynomial vanishing at all points of $A$ with leading term $X^\beta$.

The construction separates two sorts of fibers: the factor $\prod_{c\in S(\beta)}(X_1-c)$ vanishes on the first sort, and interpolation of coefficients in $X_1$ imposes vanishing on the other fibers. This supplies a relation at a corner; it does not by itself assert that this collection of interpolated polynomials is a reduced basis.

## Depends on

- [The staircase assigned to a finite set of rational points](fiber-recursion.md)
- [Finite exponent staircases and their outside corners](staircases-and-corners.md)
- [Monomial order](../../gr-bner-bases/monomial-order.md)

## Proof depends on

- [Column heights of a finite staircase](columns.md)
- [The staircase assigned to a finite set of rational points](fiber-recursion.md)

The interpolation step needs the lower-dimensional vanishing relations and the characteristic polynomials that are one at one first coordinate and zero at the other selected first coordinates; their denominators are nonzero in the given field.

## Expansion

Construct the corner polynomial using the one-variable characteristic polynomials on the complementary fibers in Lederer, §5, pp. 9–10.

## Related results

- [Generator minus its representation in a monomial basis](../interpolation-defect.md)

## Sources

- Mathias Lederer, [*The vanishing ideal of a finite set of closed points in affine space*](https://arxiv.org/pdf/math/0604133v2), J. Pure Appl. Algebra 212 (2008), 1116–1133; arXiv:math/0604133v2, §5, definition of the two sets of fibers and construction of the vanishing polynomial, pp. 9–10, especially the leading-term and vanishing assertions.
